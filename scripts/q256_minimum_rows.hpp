#pragma once
#include <algorithm>
#include <vector>
#include <cstdint>
#include <stdexcept>

// Entries are one-based column indices, with repetitions.
// Emit a triangular list in solve order. Supply unselected columns first.
struct FirstStall {
    uint32_t pivots = 0, columns = 0, rows = 0, occurrences = 0;
};

template <class Emit>
uint32_t minimum_rows(const std::vector<uint32_t> &offset, const std::vector<uint32_t> &rows,
                      const std::vector<uint32_t> &deg, Emit emit, FirstStall *stall = nullptr,
                      uint32_t width = 0) {
    using namespace std;
    using U = uint32_t;
    auto check = [](bool ok) {
        if (!ok)
            throw runtime_error("minimum row check");
    };
    U n = deg.size() - 1, count = offset.size() - 1;
    check(rows.size() < UINT32_MAX && rows.size() == offset.back());
    // Filling backwards gives decreasing row indices within each column.
    // Index rows by the number of as yet unavailable occurrences.
    vector<U> freq(n + 2), idx(rows.size());
    for (U j = 1; j <= n; j++)
        freq[j] = freq[j - 1] + deg[j];
    vector<U> left(count), next(count), prev(count);
    const U none = ~0u;
    U first = 262, head[262];
    fill(head, head + 262, none);
    auto erase = [&](U i) {
        if (prev[i] != none)
            next[prev[i]] = next[i];
        else
            head[left[i]] = next[i];
        if (next[i] != none)
            prev[next[i]] = prev[i];
    };
    auto add = [&](U i) {
        U d = left[i];
        if (!d)
            return;
        first = min(first, d);
        prev[i] = none;
        next[i] = head[d];
        head[d] = i;
        if (next[i] != none)
            prev[next[i]] = i;
    };
    for (U i = 0; i < count; i++) {
        for (U j = offset[i]; j < offset[i + 1]; j++)
            idx[--freq[rows[j]]] = i;
        left[i] = offset[i + 1] - offset[i];
        check(left[i] <= 261);
        add(i);
    }
    freq[n + 1] = rows.size();
    vector<U> solved(n + 1), pivot(n + 1), order(count);
    U rank = 0;
    for (;;) {
        while (first < 262 && head[first] == none)
            first++;
        if (stall && first > 1) {
            stall->pivots = rank;
            for (U j = 1; j <= n; j++)
                stall->columns += !solved[j] && deg[j];
            for (U size : left) {
                stall->rows += size != 0;
                stall->occurrences += size;
            }
            stall = nullptr;
        }
        if (first == 262)
            break;
        U i = head[first], x = 0;
        if (width && first > 1) {
            // Supply a single column that shortens many small rows.
            uint64_t best = 0;
            U seen = 0;
            for (U v = i; v != none && seen < width; v = next[v]) {
                for (U j = offset[v]; j < offset[v + 1]; j++) {
                    U y = rows[j];
                    if (solved[y])
                        continue;
                    seen++;
                    uint64_t score = 1;
                    for (U k = freq[y]; k < freq[y + 1]; k++) {
                        U size = left[idx[k]];
                        check(size >= 2);
                        if (size <= 7)
                            score += 1u << (3 * (7 - size));
                    }
                    if (score > best) {
                        x = y;
                        best = score;
                    }
                }
            }
            check(x);
        } else {
            for (U j = offset[i]; j < offset[i + 1]; j++) {
                U y = rows[j];
                if (solved[y])
                    continue;
                if (std::count(rows.begin() + offset[i], rows.begin() + offset[i + 1], y) == 1) {
                    x = y;
                    break;
                }
            }
            if (x) {
                pivot[x] = order[i] = ++rank;
                emit(i, x);
            }
            x = 0;
        }
        for (U j = offset[i]; j < (x ? offset[i] + 1 : offset[i + 1]); j++) {
            U y = x ? x : rows[j];
            if (solved[y])
                continue;
            solved[y] = 1;
            for (U k = freq[y]; k < freq[y + 1]; k++) {
                U r = idx[k];
                check(left[r]);
                erase(r);
                left[r]--;
                add(r);
            }
        }
    }
    for (U i = 0; i < order.size(); i++)
        if (order[i]) {
            U hit = 0;
            for (U j = offset[i]; j < offset[i + 1]; j++) {
                U p = pivot[rows[j]];
                check(p <= order[i]);
                hit += p == order[i];
            }
            check(hit == 1);
        }

    return rank;
}
