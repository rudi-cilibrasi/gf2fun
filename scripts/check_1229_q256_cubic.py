"""Verify the degree-1229 reduction with cubic pencils after 19 trace classes.

Build target, block, coverage and trace as in the preceding trace replay.
Pass their paths, then the bulk, paired, coverage and completion directories
and the --output directory of the scored trace replay. Use --hits for
previously scanned cubic hit32 and hit33. Requires a little-endian host.
"""
import argparse
from pathlib import Path
import subprocess
import tempfile

from check_1229_q256_trace import CLASSES, MIXED, SCORED, check_digest


def run(args, path):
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
    for i, (a, _, digest) in enumerate(CLASSES[:19]):
        row = args.scored/f'row{i}'
        check_digest(row, digest)
        streams.append(row)
        recovered += max(MIXED[a][3], SCORED[a])
    roots = path/'roots'
    output = subprocess.check_output([args.trace.resolve(), '--components', roots, '--ordered',
                                      cubic, full, table, block, path/'tags', *streams], text=True)
    print(output, end='', flush=True)
    check_digest(roots, 'd5ab6699e613a116c75218b9a061bb593b65de5f5e5814b2e90ece91ffd9e785')
    parameters = sum(int(z.split()[3]) for z in output.splitlines() if z.startswith('class '))
    if parameters != 50648376 or recovered != 9672305:
        raise ArithmeticError('source parameter count')
    labels, rows = path/'labels', path/'rows'
    subprocess.run([args.cover.resolve(), '--tail', paired, extra, table, roots,
                    labels, rows], check=True)
    check_digest(labels, 'c9f2d9b78fc4dcfd523ccaac9c4974bdaef9ee2b95d591c97a9c45d8893631f6')
    check_digest(rows, 'ae12ba23792ec7afe7ef7a65e9774bc924d4ef57585cb300d4a3ff2d54b3ae93')
    if not args.hits:
        subprocess.run([args.target.resolve(), '--cubic', '32', '34', path/'hit'], check=True)
    hits = [(args.hits or path)/f'hit{a}' for a in (32, 33)]
    check_digest(hits[0], 'ad184d3a171d370146fda5341ecde0d9b0e7b1fc21040f661f3c6f05fd3e8aa7')
    check_digest(hits[1], '021124c8f74dc0613e8a1f15acebd07182eb37120218a349b0e5cd66aec0f73e')
    result = subprocess.check_output([args.block.resolve(), '--tail', labels, rows, *hits], text=True)
    print(result, end='', flush=True)
    if result.splitlines() != [
            'columns 10238248 poles 90058719',
            'cubic 2920917 cumulative 105401901',
            'cubic 2918798 cumulative 120683762',
            'pivots 10172863 remaining 65385',
            'isolated 65385 code sum 105184478 left 0']:
        raise ArithmeticError('substitution counts')
    print('Inputs', parameters-recovered)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('target', 'block', 'cover', 'trace', 'bulk', 'paired', 'coverage',
                 'completion', 'scored', '--hits'):
        parser.add_argument(name, type=Path)
    with tempfile.TemporaryDirectory() as tmp:
        run(parser.parse_args(), Path(tmp))
