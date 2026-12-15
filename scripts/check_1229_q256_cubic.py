"""Verify the degree-1229 reduction with cubic pencils after 14 through 19 trace classes.

Build target, block, coverage and trace as in the preceding trace replay.
Pass their paths, then the bulk, paired, coverage and completion directories
and the --output directory of the scored trace replay. Use --hits for
previously scanned cubic files. For --classes 14 through 16 place shifted streams in
the same directory with names shift32, shift33, ... if using --hits.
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
    '38890cf6d6c725fe895e937c3c7fbe8906139fb22f978fc35ca2c7101fa05080',
    'dfa41680fa8120e23d58deb250f78d31f7f7ba3fe1fbceb65842e12145ca35e7',
    '902c63ed5870c32b1293986685ed7d6779cab6f01cc79aed51f9485121ad99bd',
    'd5db162304fd7f27992562189768c7a44289f9e2a5456010f0f60087b4a83b9b',
)
SHIFTED = (
    'e0cf6e2c314b36d29f8ffd1fb5d888fdd568566b97158f7b4ff449467222ee6d',
    'dec827f221d1373b0f0f09ff5a66685f2a570bffaf0fa8a0f9930267a513addd',
    'e4044255c52d6f71db7256ed5bdb2c184b69bda6f8969cf70e35709018152fb0',
    '8ecaa4edebb882e95ded9f04d343bc7f70fe39cdeaea314c3a36a56e3c6707b3',
)

EXPECTED = {
    14: [
            'columns 24189981 poles 232711182',
            'residual 585793 cumulative 234492195',
            'cubic 2920917 cumulative 274139801',
            'cubic 2918798 cumulative 313705740',
            'cubic 2917166 cumulative 353330206',
            'cubic 2921346 cumulative 392986104',
            'cubic 2919660 cumulative 432607343',
            'cubic 2916085 cumulative 472252326',
            'cubic 2919257 cumulative 511899347',
            'cubic 2916798 cumulative 551472507',
            'cubic 2919440 cumulative 591164949',
            'cubic 2922641 cumulative 630860424',
            'cubic 2918158 cumulative 670466010',
            'cubic 2918126 cumulative 710075409',
            'supplied 2288578',
            'pivots 24187179 remaining 2802',
            'isolated 2802 code sum 4522537 left 0'],
    15: [
            'columns 20458743 poles 193547211',
            'residual 368412 cumulative 194664618',
            'cubic 2920917 cumulative 227625122',
            'cubic 2918798 cumulative 260524310',
            'cubic 2917166 cumulative 293491920',
            'cubic 2921346 cumulative 326469728',
            'cubic 2919660 cumulative 359425307',
            'cubic 2916085 cumulative 392369463',
            'cubic 2919257 cumulative 425344876',
            'cubic 2916798 cumulative 458253522',
            'cubic 2919440 cumulative 491251371',
            'cubic 2922641 cumulative 524240901',
            'cubic 2918158 cumulative 557170381',
            'cubic 2918126 cumulative 590087847',
            'supplied 1324494',
            'pivots 20456313 remaining 2430',
            'isolated 2430 code sum 3947494 left 0'],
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
    17: [
            'columns 14552286 poles 132683104',
            'cubic 2920917 cumulative 155304634',
            'cubic 2918798 cumulative 177856231',
            'cubic 2917166 cumulative 200450195',
            'cubic 2921346 cumulative 223055383',
            'cubic 2919660 cumulative 245652126',
            'cubic 2916085 cumulative 268238488',
            'supplied 229775',
            'pivots 14549296 remaining 2990',
            'isolated 2990 code sum 4806097 left 0'],
    16: [
            'columns 17274019 poles 160480453',
            'cubic 2920917 cumulative 187806888',
            'cubic 2918798 cumulative 215090834',
            'cubic 2917166 cumulative 242422582',
            'cubic 2921346 cumulative 269766343',
            'cubic 2919660 cumulative 297091875',
            'cubic 2916085 cumulative 324394300',
            'cubic 2919257 cumulative 351731825',
            'cubic 2919440 cumulative 379083114',
            'supplied 597630',
            'pivots 17271096 remaining 2923',
            'isolated 2923 code sum 4727116 left 0'],
}

# Signed forest, quartic table and projected pole rows.
PROJECTIONS = {
    14: (
        '9b98b0eee20ffe377acbbf97ffecd12237a24ecae469b35d130cf5f2fe675e85',
        'ded3eedb9d17b4dc990975273f097c240a10a421ef37615a47a84f2c4e33c3fa',
        '2ce0fa8baefbccab08d327419ad64a95cbaf6245c7d25c490620bb8f844e54e3'),
    15: (
        '7bb175d1409e719f39d7337e38e3e7f70263b0c6aa225a70d8d13cd3608371fe',
        '6f280b88189160ed7a9570729e5ba993fdb9fa58df399c3c060ce31029e3a35a',
        '38ca25451261d19c48261f07fedde7a8ce8da2308833f6ffc63fb455530b52e2'),
    16: (
        '5d57d5efbd776e938ae6880584bf0c3ee24cddd95ef8c7b47ed4ac2260f42781',
        '3df3838d3ce36c107c4537ee9fd93cd1dc2684ecb6f8ac9bf406b32dd8d9ca1d',
        'fc71146279640f2e71164c1b5e7cb25c3e1a5de0124a40c426d01540a5c3f054'),
    17: (
        '1026e7f8d6988b3806e4147bb2cdf7a4c5498547b0d8c25412e765c152fd990e',
        '41a9263647fe8630b4a3b927ee443eee7330ad5de0a4ac975d524fdb592a8100',
        '80f870682a65709692bae0650b0a0d0ba4d999b3412673ade26547d6ce10c260'),
    18: (
        '45b53b921c47d0bdfb851f9db5283b7e5b9e81b2379611e7bf81dce7caa98eef',
        '48b3f4bc8143dbcf9ce3d19517b834e87aa7ad96fd94cd1d4e9a0da5ee7b89ed',
        'e6c4d8b8af2aafc070c894c86c7bf9676ffd357425ec658d44569c80726dbe77'),
    19: (
        'd5ab6699e613a116c75218b9a061bb593b65de5f5e5814b2e90ece91ffd9e785',
        'c9f2d9b78fc4dcfd523ccaac9c4974bdaef9ee2b95d591c97a9c45d8893631f6',
        'ae12ba23792ec7afe7ef7a65e9774bc924d4ef57585cb300d4a3ff2d54b3ae93'),
}
COUNTS = {14: (44169062, 6671053), 15: (45808518, 7283546), 16: (47252807, 7891731), 17: (48528149, 8494080), 18: (49653537, 9088170), 19: (50648376, 9672305)}


def run(args, path):
    shorter = args.classes < 19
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
    residual = path/'residual'
    export = ['--residual', residual] if args.classes <= 15 else []
    output = subprocess.check_output([args.trace.resolve(), *export, '--components', roots, '--ordered',
                                      cubic, full, table, block, path/'tags', *streams], text=True)
    print(output, end='', flush=True)
    check_digest(roots, PROJECTIONS[args.classes][0])
    parameters = sum(int(z.split()[3]) for z in output.splitlines() if z.startswith('class '))
    if (parameters, recovered) != COUNTS[args.classes]:
        raise ArithmeticError('source parameter count')
    labels, rows = path/'labels', path/'rows'
    subprocess.run([args.cover.resolve(), '--tail', paired, extra, table, roots,
                    labels, rows], check=True)
    check_digest(labels, PROJECTIONS[args.classes][1])
    check_digest(rows, PROJECTIONS[args.classes][2])
    hits = list(export)
    if export:
        check_digest(residual, {14: '3fd0c0a2ab577fbf46a5935d1669f9afe53ee1062a7047d13c44026a00c79e12',
                                15: '0e5fe21464c60a903397b58c18cfb1be634c8bbce23445f875810b2ec7b2b406'}[args.classes])
    cubic_count, shift_count = {14: (8, 4), 15: (8, 4), 16: (7, 1), 17: (6, 0),
                                18: (4, 0), 19: (2, 0)}[args.classes]
    for prefix, flag, digests in [('hit', '--cubic', HITS[:cubic_count]),
                                  ('shift', '--shift', SHIFTED[:shift_count])]:
        if not digests:
            continue
        if not args.hits:
            subprocess.run([args.target.resolve(), flag, '32', str(32+len(digests)),
                            path/prefix], check=True)
        if flag == '--shift':
            hits.append(flag)
        for a, digest in enumerate(digests, start=32):
            hit = (args.hits or path)/f'{prefix}{a}'
            check_digest(hit, digest)
            hits.append(hit)
    inputs = 0
    if shorter:
        name = {14: 'fourteen', 15: 'fifteen', 16: 'sixteen', 17: 'seventeen', 18: 'inputs'}[args.classes]
        cert = Path(__file__).resolve().parents[1]/f'data/degree-1229-q256-{name}.bin.gz'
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
    parser.add_argument('--classes', type=int, choices=sorted(EXPECTED), default=19)
    with tempfile.TemporaryDirectory() as tmp:
        run(parser.parse_args(), Path(tmp))
