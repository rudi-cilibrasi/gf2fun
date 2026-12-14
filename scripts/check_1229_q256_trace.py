"""Verify the trace classes used for simultaneous degree-32 elimination.

Pass target, block, coverage, trace and peel executables, then replay
directories from bulk (--forest), quartic, paired, coverage and completion.
Use --classes 7, 11, 16 or 20 for the ordered reduction, or 3 for the earlier proof.
Add --recover to --classes 16 or 20 to solve for source parameters.
Add --forward with --classes 20 --recover for the forward substitution and
the supplementary pencils. Add --components to retain the signed components
for the paired calculation. Add --mixed to admit compact occurrences of new
source parameters. Add --scored to --mixed to choose one input at each stall.
Use --workers to check its pencils in parallel.
Use --hits to reuse the target scanner's hit0, hit1, ... streams.
--output keeps all regenerated streams. Requires a little-endian host.
"""
import argparse
import struct
import subprocess
import tempfile
from pathlib import Path

from check_1229_q256_block import B, RING, T, H, L, CORRECTION, MODULUS, binary_norm
from check_1229_q256_bulk import DIGESTS, check_digest

CLASSES = (
    (32, '1bce9580b539294ba978c9dafcd358a7f9756329a3d537d2155cf8a9b9d1f5ef',
     'cdc557061f1c12e33dabb9453fa94f39dcc3bd3919868821eb647a0b6c06d740'),
    (33, 'a57b1a37bf19e384a8df8184d9077705db2a4503e862edd94843c2271ebf1425',
     '906cea313decce0175e3106777ffd3492fb748e3da7f8b3b2f02c9b13e4ba2a1'),
    (34, 'cdcb32fbe42cb74eab67ca59fdd8ef4404b6406f2462436cb5625663e64f662f',
     '2936849aa42cebeb5672d825393e1653e6d9b939c8dcaf8f1eaa93659a3ee1bc'),
    (35, 'e1461ca127a3cca4ac23fab464f29003bbe3614721a4255978fe2523fa1624bd',
     '600f5bfa98cc1ac3453039ae2abac2c5f89cdfd20ee1e781d15e12cdf3512038'),
    (36, '54c4b498ac561586c5994ed80b20395b219a5e09eb32705bc78ae15c36f2cb3c',
     '1602e76f6ba8563fc8f8996a26c23a65f4d5ecfc52debca9163178741a6e1645'),
    (37, '3735a0397649bd2b7d58f835d3fb93b06c4289fa46fca71696098816a52b9402',
     'fa3be80cddcf85ad9b78cb86a3be6080451e019d831a5790dbc8e27baa2579d2'),
    (38, '9430811155c28037ca4d56bd7f67cad6bbdaa4fe6a53abe5a7c261928f14cd41',
     '70240ff38042fc92a628478dfc73a97a819293a73005e40865355bc08ddeea3d'),
    (39, '25739193353cdf98b8c57c4bfd1bc3b0733d713c1bad0722a640a8d58fac8f63',
     'bc594a54522e871f8f2f2ae7c471b2b88bfcf7e08a5bd8d186eb49cf2e0f1809'),
    (46, 'e51cefaf685043724feeef928490938fc7cd4f8734e4701c2acb10c8f1dba3c5',
     'd1246200911879296a5a569cfaf19035e75e4472eb4b4b378c81f8ad6360f6d3'),
    (47, '7cbbc9c05ca95db7a5e687f42cf18daac4082777e34601a2c74873149e248302',
     '241619fd3daa304ae832aded2345b7f2e3d4c2c4d007c289b0c4117e63213539'),
    (48, '73c2b91fb4c4652038fbccb69178b8d9a8b1cb8c5d6bdcc8231f63a850d6c94a',
     '30ed1014131cdf085c49aa05c9b2e9564d121ed4f9161bc909c591b6bae42c55'),
    (49, '696c154746e343dfe12e055b1c24f8efd89ee19a448009acecb0d25ed8441eab',
     'bae28a48e675be829e30155b4e51bb3f042917f0e77d562e88937376cced3769'),
    (50, 'de953b30ce64137165c97e451fdf7656d7251fe0ebf5f3d2d9afdb47e86e0953',
     '6a57b5952da7a5265e405f17aa5511498774b4181059b21269c55af921c95dc3'),
    (51, '8de6d4bbd472f96471c4464bdbc94c1d1585d2b0c2e41468ef325c5691f5a528',
     '564b2c1683df165953e2a6a7fc32d8c047f3c75628d75efeb2b06adc36c450fc'),
    (110, 'cbb4be2d3144069571a3aa60ac838a888edc7b82a5b096598fc730ec451e0a0d',
     '42386b3e2c50a8ef38f55886afeaf7e362ef9d2657d7cbe5133ffea50fbb20af'),
    (111, 'a72e332069a38f840169f140258b5bb523f668426e519ff17ba0759e7da25a1b',
     '7abdf6dc8ca62fa5fba294b827ca3dce5bcd03d4665457d94bc7f5804a33b0ff'),
    (3, 'f39f6cd239a520bb2b18aa3f148d5478219e9a102389bc4858887d7acc642ada',
     '4fd0563d53680a432f1e7466b1470aede41b12415d7eac2b01b8dc62bc86e269'),
    (6, '0a39d13e68ec53dd261c50423ae8ba0e5550dbd3100d4f419e0660c3f8da0ce0',
     '9028c7e2786af0b10132a7707fdfe25ac2a171d9f480916cd5c5b799aa62d970'),
    (7, '1b633ebfe967d58cb12001a4d44e6201627e3a0ed632176b1feb234e67f5cc58',
     '6db7359f7f739bb5a2319f6836e2183d655fea7d6f3402d157e5379b6761823c'),
    (8, '80a1862598f2a84f97dfa4879a3cbfa8d0ea2d9ff442f93e25b851a1ba27796c',
     '56fb792c1959c3fb97ce2cd30efe23f60771e1da97fdcb772c8d76e8795d173d'),
)

EXPECTED = {
    3: (
        46242244,
        '3204d51ed2fb96f3e7d81d646c8ba52c4c4cdb72cc944c6c8a2e79b4cecbe0d7',
        '03e7fee9f9b66eb47ec2b9055a7c0775acb310e98ab6e4e6f43f12ed35eab884',
    ),
    7: (
        61556470,
        'a428b962364645ad62fb7e5624a5d1976cc27d5bec87e26362a8a0da0b901754',
        '132d33909d9f76f0b165224694fc9c68ed9a7ccb3ef0f49534a15e065f0e79e6',
    ),
    11: (
        72786043,
        'c455bc501b25b3289ccd02201f9cb5c85760ad964c76a6a30d7c30d1f969d166',
        '65491ad1e5d52c3c8f8edd0e193b0cf016f4f5cd6b04cfa10ee4c39576d67dbe',
    ),
    16: (
        80105387,
        '2486f340c2b2eb35f09fa99a304b1f3aa568e64e4048aecb1b229a007f46df38',
        '05ca63c912ee14e93a6c3a1a6dccf1533233ddc4736c638507a2dd6ea053498d',
    ),
    20: (
        81477333,
        '958df78449c97850bcdb5b1eef22858a43e77f74c9aa5a7b795a00111970cc7c',
        '10baa5e0719e0ba3a9d5c54c2b1d5ecb6fdd0d90ead5753e70a0a3d41ba22054',
    ),
}


RECOVERY = {
    32: (431302, 157061),
    33: (485574, 199242),
    34: (551420, 252635),
    35: (630312, 318104),
    36: (726039, 400479),
    37: (839127, 448673),
    38: (980291, 449696),
    39: (1149081, 446859),
    46: (1354444, 442930),
    47: (1598488, 437434),
    48: (1869919, 431342),
    49: (2181052, 423107),
    50: (2506193, 414121),
    51: (2837035, 403581),
    110: (3154415, 393546),
    111: (3451452, 383368),
    3: (3721834, 372960),
    6: (3955340, 362522),
    7: (4162818, 352498),
    8: (4341389, 341886),
}


FORWARD = {
    32: 157061,
    33: 199242,
    34: 252635,
    35: 318104,
    36: 400394,
    37: 453784,
    38: 489170,
    39: 516883,
    46: 540792,
    47: 560060,
    48: 574558,
    49: 585653,
    50: 593059,
    51: 596052,
    110: 595975,
    111: 592273,
    3: 587049,
    6: 579083,
    7: 569269,
    8: 558231,
}

# Extra rows, total occurrences, forward and reverse pivot counts.
MIXED = {
    32: (43085, 11715434, 190367, 190367),
    33: (50192, 14556771, 239722, 239722),
    34: (57868, 17980363, 300871, 300871),
    35: (66754, 21971614, 375327, 375327),
    36: (77811, 26773943, 441878, 448269),
    37: (91090, 32226982, 479247, 450747),
    38: (105744, 38570658, 508919, 449849),
    39: (121268, 45374543, 533513, 447046),
    46: (137980, 52758910, 554706, 442756),
    47: (153609, 59989152, 571892, 437142),
    48: (164865, 66037626, 584223, 430627),
    49: (169984, 71020001, 593828, 422192),
    50: (168758, 73992301, 599232, 413289),
    51: (161452, 74847306, 601051, 402784),
    110: (149339, 73830994, 599665, 393143),
    111: (135723, 71316942, 595581, 382673),
    3: (122000, 67948858, 589155, 372420),
    6: (107478, 63714697, 580531, 361871),
    7: (95253, 59280166, 570644, 351518),
    8: (83681, 54841116, 559010, 341698),
}

# Forward pivots with the scored choice at a stall.
SCORED = {
    32: 190367,
    33: 239722,
    34: 300871,
    35: 375327,
    36: 446990,
    37: 485974,
    38: 516912,
    39: 542300,
    46: 564418,
    47: 582165,
    48: 595196,
    49: 605200,
    50: 611084,
    51: 613248,
    110: 612493,
    111: 608185,
    3: 602349,
    6: 594090,
    7: 584135,
    8: 572278,
}

FORWARD_DIGEST = 'fc9b41be3c60181204d06f9042d9e1a45e7ab7fcb85ac4ed961b82d8f86b20fc'


def supplementary(pivots, tags, block):
    """Use only pivots before the first stall, then one pencil per residual label."""
    from check_1229_q256_block import DATA, polynomial, support

    known = bytearray(1 << 30)
    with tags.open('rb') as stream:
        if stream.readinto(known) != len(known):
            raise ArithmeticError('exclusion table')
    if 134215680 - (len(known)-known.count(0)) != 7671640:
        raise ArithmeticError('complement count')
    prefix = 7196168
    with pivots.open('rb') as stream:
        for _, h in struct.iter_unpack('<2I', stream.read(8*prefix)):
            if known[h >> 2]:
                raise ArithmeticError('repeated or excluded pivot')
            known[h >> 2] = 1
    cert = DATA/'degree-1229-q256-residual.txt'
    targets = set()
    for line in cert.read_text().splitlines():
        h, a, n = map(int, line.split())
        if not 0 <= n < 65536 or not 0 <= h < 2**32:
            raise ArithmeticError('pencil parameters')
        target = polynomial(2**32+h)
        if h in targets or target.factor()[1] != [(target, 1)]:
            raise ArithmeticError('target label')
        labels = support(h, a, n, True)
        if {v for v in labels if not known[v >> 2]} != {h}:
            raise ArithmeticError('unresolved support')
        targets.add(h)
    if len(targets) != 477:
        raise ArithmeticError('target count')
    with block.open() as stream:
        if any(int(line.split()[0]) in targets for line in stream):
            raise ArithmeticError('block overlap')
    return prefix+len(targets)


def samples(hit, rows):
    def substitute(f):
        return sum((f[i]*H**i*L**(4-i) for i in range(f.degree()+1)), RING.zero())

    with hit.open('rb') as a, rows.open('rb') as b:
        for j in range(16):
            i = j*(hit.stat().st_size//8-1)//15
            a.seek(8*i)
            b.seek(20*i)
            p, c = struct.unpack('<2I', a.read(8))
            expected = sorted(h for h in struct.unpack('<5I', b.read(20)) if h)
            u = RING([B[x] for x in p.to_bytes(4, 'little')]+[B[1]])
            v = RING([B[c & 255], B[c >> 8], B[1]])
            source, rem = divmod(u**256*v+v**256*u, T**256+T)
            if rem != RING.zero():
                raise ArithmeticError('source division')
            compact, rem = divmod(u*substitute(v)+v*substitute(u), T*L+H)
            if rem != RING.zero() or compact.degree() != 20:
                raise ArithmeticError('compact division')
            d = binary_norm(compact, RING)
            if d.pow_mod(256, MODULUS) != CORRECTION*binary_norm(source, RING) % MODULUS:
                raise ArithmeticError('field identity')
            actual = []
            for f, e in d.factor()[1]:
                if 32 % f.degree() and 24 % f.degree():
                    raise ArithmeticError('unsupported compact factor')
                if f.degree() == 32:
                    actual.extend([sum(int(f[k]) << k for k in range(32))]*e)
            if sorted(actual) != expected:
                raise ArithmeticError('compact multiplicity')


def source_samples(hit, table, coefficient):
    # Check all finite fibres of two pencils with independent arithmetic.
    elements = {tuple(x.to_list()): i for i, x in enumerate(B)}
    with hit.open('rb') as stream, table.open('rb') as maps:
        for j in (1, 2):
            stream.seek(8*(j*(hit.stat().st_size//8)//3))
            p, c = struct.unpack('<2I', stream.read(8))
            u = RING([B[x] for x in p.to_bytes(4, 'little')]+[B[1]])
            v = RING([B[c & 255], B[c >> 8], B[1]])
            for k in B:
                f = u+v*k
                if f[3] != B[coefficient]:
                    raise ArithmeticError('source class mismatch')
                code = sum(elements[tuple(f[i].to_list())] << (8*i) for i in range(3))
                maps.seek(4*code)
                actual, = struct.unpack('<I', maps.read(4))
                expected = 0
                if f.is_irreducible():
                    norm = binary_norm(f, RING)
                    expected = sum(int(norm[i]) << i for i in range(32))
                if actual != expected:
                    raise ArithmeticError('quartic lookup mismatch')


def component_pencil(row):
    from check_1229_q256_block import polynomial, support
    h, a, n = row
    if not (0 <= h < 2**32 and 0 <= a < 2**32 and 0 <= n < 65536):
        raise ArithmeticError('invalid component pencil')
    target = polynomial(2**32+h)
    if target.factor()[1] != [(target, 1)]:
        raise ArithmeticError('reducible component label')
    return h, support(h, a, n, True)


def check_components(targets, blocked, cert, workers):
    from concurrent.futures import ProcessPoolExecutor
    check_digest(targets, '55d07aaefee112a7683034de36b747334acbd7fa5ede7d13bfdd5393df86c792')
    check_digest(blocked, '8222c2490d412cd6ee250672ec0bfcecaa3e9bc71d36fe8b6febf37658401359')
    missing = set(map(int, targets.read_text().splitlines()))
    flags = blocked.read_bytes()
    rows = [tuple(map(int, line.split())) for line in cert.read_text().splitlines()]
    if len(missing) != 7387 or len(rows) != len(missing) or flags.count(1) != 484953:
        raise ArithmeticError('component counts')
    with ProcessPoolExecutor(max_workers=workers) as pool:
        for h, labels in pool.map(component_pencil, rows, chunksize=8):
            if h not in missing or {v for v in labels if flags[v >> 2]} != {h}:
                raise ArithmeticError('unresolved component support')
            missing.remove(h)
    if missing:
        raise ArithmeticError('missing component pencil')


def grouped(args, path, paired, table, tags, block, roots, other):
    from check_1229_q256_block import DATA
    check_digest(roots, '6eebc6af711bca3bad008417f43be7d831db355e748c6d0991034c3dad3fdbcd')
    targets, blocked = path/'targets', path/'blocked'
    log = subprocess.check_output([args.peel.resolve(), '--components', paired, roots,
                                   table, tags, block, targets, blocked], text=True)
    print(log, end='', flush=True)
    for line in ('labels 8538955 occurrences 68186350',
                 'present 8057070 pivots 8056823 stall 8056573 unresolved 497 in 250 rows',
                 'extra 7387 blocked 484953 block 474995'):
        if line not in log.splitlines():
            raise ArithmeticError('component pivots')
    cert = DATA/'degree-1229-q256-components.txt'
    check_components(targets, blocked, cert, args.workers)
    # The trace program already included the 474995 retained block labels.
    total = other+8056573+7387
    expected = 92759828 if args.mixed else 92403487
    if total != (92928658 if args.scored else expected):
        raise ArithmeticError('component total')
    print('Combined pivots', total, 'remaining', 134215680-total)


def run(args, path):
    paired, extra = args.paired/'equations', args.coverage/'extra'
    cubic, joint, full = args.bulk/'equations', args.quartic/'joint', args.completion/'full'
    for name, digest in DIGESTS.items():
        check_digest(args.bulk/name, digest)
    check_digest(cubic, '59178cf65359ee28615553ad60681aade640355878ba1078202b3a78338757c2')
    check_digest(paired, '04b7dd1d73d73ac6a79c06e94673f909182c96f79d086e0b808d2e9708eb1374')
    check_digest(extra, '29f5c23f7c2cbc44299b44e18211a434c85910d0f638c678676d17cde643e73e')
    check_digest(joint, 'b201bece2822db3c16651da1e56258b77cc947549de80ea0caecaeb429555c35')
    check_digest(full, '5fffbd9d1be134deb10305104ef6c86d1306b51ba08bde8bf9a0af9e5dc2f671')
    block, table, tags, pivots = (path/s for s in ('block', 'table', 'tags', 'pivots'))
    maps = [path/'map'] if args.recover else []
    subprocess.run([args.cover.resolve(), paired, extra, cubic, joint, path/'missing',
                    path/'projected', path/'previous', block, table, *maps], check=True)
    check_digest(block, 'd82671b8991ebfd78609efc8f272b745872b38592f7a56c564f6dd4dbc03ca89')
    check_digest(table, '954894015da1e5d9abe1e1e53172ebf7c7d77d5f08691730f5f1e82460ef7178')
    if not args.hits:
        subprocess.run([args.target.resolve(), '--trace', '0', str(args.classes), path/'hit'],
                       check=True)
    streams = []
    for i, (coefficient, digest, compact) in enumerate(CLASSES[:args.classes]):
        hit, row = (args.hits or path)/f'hit{i}', path/f'row{i}'
        check_digest(hit, digest)
        subprocess.run([args.block.resolve(), '--trace', hit, row, str(coefficient)], check=True)
        check_digest(row, compact)
        samples(hit, row)
        if args.recover:
            source_samples(hit, path/f'map{coefficient}', coefficient)
        streams.append(row)
    mode = ['--ordered'] if args.classes >= 7 else []
    if args.recover:
        mode = ['--recover', *maps, (args.hits or path)/'hit', *mode]
    if args.forward:
        mode.insert(0, '--minimum')
    if args.components:
        if args.mixed:
            mode.insert(0, '--scored' if args.scored else '--mixed')
        roots = path/'roots'
        mode = ['--components', roots, *mode]
    result = subprocess.check_output([args.trace.resolve(), *mode, cubic, full, table, block, tags,
                                      *streams], text=True)
    print(result, end='', flush=True)
    other = int(result.split()[-1])
    expected, pivots_digest, tags_digest = EXPECTED[args.classes]
    if args.recover:
        rows = [line.split() for line in result.splitlines() if line.startswith('source class ')]
        counts = [(int(z[2]), int(z[4]), int(z[6])) for z in rows]
        expected_rows = [(a, m, r) for a, (m, r) in list(RECOVERY.items())[:args.classes]]
        if args.mixed:
            added = [z.split() for z in result.splitlines() if z.startswith('added ')]
            if [(int(z[1]), int(z[3]), int(z[5])) for z in added] != [
                    (a, c, n) for a, (c, n, f, r) in MIXED.items()]:
                raise ArithmeticError('mixed projection')
            expected_rows = [(a, m+MIXED[a][0], MIXED[a][3]) for a, m, r in expected_rows]
        if args.forward:
            forward = {k: v[2] for k, v in MIXED.items()} if args.mixed else FORWARD
            if args.scored:
                forward = SCORED
            stats = [line.split() for line in result.splitlines() if line.startswith('forward ')]
            if [(int(z[1]), int(z[3]), int(z[5])) for z in stats] != [
                    (a, forward[a], r) for a, m, r in expected_rows]:
                raise ArithmeticError('forward and reverse counts')
            expected_rows = [(a, m, max(r, forward[a])) for a, m, r in expected_rows]
        if counts != expected_rows:
            raise ArithmeticError('source pivots')
        expected += sum(r for a, m, r in counts)
    check_digest(tags, tags_digest)
    if args.components:
        if 'free 8538955 nonzero 9529449' not in result.splitlines():
            raise ArithmeticError('component counts before projection')
        return grouped(args, path, paired, table, tags, block, roots, other)
    cmd = [args.peel.resolve(), paired, cubic, full, args.bulk/'product.txt',
           args.bulk/'seroussi.txt', pivots, tags]
    if args.forward:
        cmd.insert(1, '--minimum')
        paired_log = subprocess.check_output(cmd, text=True)
        print(paired_log, end='', flush=True)
        for line in ('labels 7196645 occurrences 54892355',
                     'first stall 7196168 columns 477 rows 240 occurrences 480',
                     'pivots 7196408'):
            if line not in paired_log.splitlines():
                raise ArithmeticError('paired counts')
        check_digest(pivots, FORWARD_DIGEST)
        if other+pivots.stat().st_size//8 != 91564446:
            raise ArithmeticError('forward total')
        total = other+supplementary(pivots, tags, block)
        if total != 91564683:
            raise ArithmeticError('supplementary total')
        print('Combined pivots', total, 'remaining', 134215680-total)
        return
    subprocess.run(cmd, check=True)
    check_digest(pivots, pivots_digest)
    total = other+pivots.stat().st_size//8
    if total != expected:
        raise ArithmeticError('elimination total')
    print('Combined pivots', total, 'remaining', 134215680-total)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('target', 'block', 'cover', 'trace', 'peel', 'bulk', 'quartic', 'paired',
                 'coverage', 'completion', '--hits', '--output'):
        parser.add_argument(name, type=Path)
    parser.add_argument('--classes', type=int, choices=sorted(EXPECTED), default=3)
    parser.add_argument('--recover', action='store_true')
    parser.add_argument('--forward', action='store_true')
    parser.add_argument('--components', action='store_true')
    parser.add_argument('--mixed', action='store_true')
    parser.add_argument('--scored', action='store_true')
    parser.add_argument('--workers', type=int, default=1)
    args = parser.parse_args()
    if args.scored and not args.mixed:
        parser.error('--scored requires --mixed')
    if args.mixed and not args.components:
        parser.error('--mixed requires --components')
    if args.components and not args.forward:
        parser.error('--components requires --forward')
    if args.workers < 1:
        parser.error('--workers must be positive')
    if args.forward and not (args.recover and args.classes == 20):
        parser.error('--forward requires --classes 20 --recover')
    if args.recover and args.classes not in (16, 20):
        parser.error('--recover requires --classes 16 or 20')
    if args.output:
        args.output.mkdir()
        run(args, args.output)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(args, Path(tmp))
