"""Verify the degree-1229 reduction with cubic pencils after 19 or 18 trace classes.

Build target, block, coverage and trace as in the preceding trace replay.
Pass their paths, then the bulk, paired, coverage and completion directories
and the --output directory of the scored trace replay. Use --hits for
previously scanned cubic files. Use --classes 18 for the additional inputs.
Requires a little-endian host.
"""
import argparse
import gzip
from pathlib import Path
import subprocess
import tempfile

from check_1229_q256_trace import CLASSES, MIXED, SCORED, check_digest


# Digests in order of increasing quadratic coefficient of U.
HITS = (
    'ad184d3a171d370146fda5341ecde0d9b0e7b1fc21040f661f3c6f05fd3e8aa7',
    '021124c8f74dc0613e8a1f15acebd07182eb37120218a349b0e5cd66aec0f73e',
    '6cbfe994d83ee946631be85f790a3705deac090edfac8c0fb3a82b07a5f17b63',
    '0829b4ad8208772e0dc0ab5dcc1a8492aa72b92890f2fbbae5fec5388ed1ec1b',
)

EXPECTED = {
    19: [
            'columns 10238248 poles 90058719',
            'cubic 2920917 cumulative 105401901',
            'cubic 2918798 cumulative 120683762',
            'pivots 10172863 remaining 65385',
            'isolated 65385 code sum 105184478 left 0'],
    18: [
            'columns 12225323 poles 109441813',
            'cubic 2920917 cumulative 128076274',
            'cubic 2918798 cumulative 146668918',
            'cubic 2917166 cumulative 165300909',
            'cubic 2921346 cumulative 183952502',
            'supplied 34708',
            'pivots 12222284 remaining 3039',
            'isolated 3039 code sum 4813363 left 0'],
}


def run(args, path):
    shorter = args.classes == 18
    paired, extra = args.paired/'equations', args.coverage/'extra'
    cubic, full = args.bulk/'equations', args.completion/'full'
    table, block = args.scored/'table', args.scored/'block'
    check_digest(paired, '04b7dd1d73d73ac6a79c06e94673f909182c96f79d086e0b808d2e9708eb1374')
    check_digest(extra, '29f5c23f7c2cbc44299b44e18211a434c85910d0f638c678676d17cde643e73e')
    check_digest(cubic, '59178cf65359ee28615553ad60681aade640355878ba1078202b3a78338757c2')
    check_digest(full, '5fffbd9d1be134deb10305104ef6c86d1306b51ba08bde8bf9a0af9e5dc2f671')
    check_digest(block, 'd82671b8991ebfd78609efc8f272b745872b38592f7a56c564f6dd4dbc03ca89')
    check_digest(table, '954894015da1e5d9abe1e1e53172ebf7c7d77d5f08691730f5f1e82460ef7178')
    streams = []
    recovered = 0
    for i, (a, _, digest) in enumerate(CLASSES[:args.classes]):
        row = args.scored/f'row{i}'
        check_digest(row, digest)
        streams.append(row)
        recovered += max(MIXED[a][3], SCORED[a])
    roots = path/'roots'
    output = subprocess.check_output([args.trace.resolve(), '--components', roots, '--ordered',
                                      cubic, full, table, block, path/'tags', *streams], text=True)
    print(output, end='', flush=True)
    check_digest(roots, '45b53b921c47d0bdfb851f9db5283b7e5b9e81b2379611e7bf81dce7caa98eef'
                 if shorter else 'd5ab6699e613a116c75218b9a061bb593b65de5f5e5814b2e90ece91ffd9e785')
    parameters = sum(int(z.split()[3]) for z in output.splitlines() if z.startswith('class '))
    if (parameters, recovered) != ((49653537, 9088170) if shorter else (50648376, 9672305)):
        raise ArithmeticError('source parameter count')
    labels, rows = path/'labels', path/'rows'
    subprocess.run([args.cover.resolve(), '--tail', paired, extra, table, roots,
                    labels, rows], check=True)
    check_digest(labels, '48b3f4bc8143dbcf9ce3d19517b834e87aa7ad96fd94cd1d4e9a0da5ee7b89ed'
                 if shorter else 'c9f2d9b78fc4dcfd523ccaac9c4974bdaef9ee2b95d591c97a9c45d8893631f6')
    check_digest(rows, 'e6c4d8b8af2aafc070c894c86c7bf9676ffd357425ec658d44569c80726dbe77'
                 if shorter else 'ae12ba23792ec7afe7ef7a65e9774bc924d4ef57585cb300d4a3ff2d54b3ae93')
    digests = HITS if shorter else HITS[:2]
    if not args.hits:
        subprocess.run([args.target.resolve(), '--cubic', '32', str(32+len(digests)),
                        path/'hit'], check=True)
    hits = []
    for a, digest in enumerate(digests, start=32):
        hit = (args.hits or path)/f'hit{a}'
        check_digest(hit, digest)
        hits.append(hit)
    inputs = 0
    if shorter:
        cert = Path(__file__).resolve().parents[1]/'data/degree-1229-q256-inputs.bin.gz'
        supplied = path/'supplied'
        bitmap = gzip.decompress(cert.read_bytes())
        supplied.write_bytes(bitmap)
        inputs = sum(x.bit_count() for x in bitmap)
        hits.append(supplied)
    mode = '--seed' if shorter else '--tail'
    result = subprocess.check_output([args.block.resolve(), mode, labels, rows, *hits], text=True)
    print(result, end='', flush=True)
    if result.splitlines() != EXPECTED[args.classes]:
        raise ArithmeticError('substitution counts')
    print('Inputs', parameters-recovered+inputs)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('target', 'block', 'cover', 'trace', 'bulk', 'paired', 'coverage',
                 'completion', 'scored', '--hits'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--classes', type=int, choices=(18, 19), default=19)
    with tempfile.TemporaryDirectory() as tmp:
        run(parser.parse_args(), Path(tmp))
