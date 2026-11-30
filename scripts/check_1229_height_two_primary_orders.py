"""Check the four known prime-index tests for every height-two (6,246) linear norm.

Use python-flint. The default reconstructs the flag bank from its exceptions
and cross-checks the first bit against the independently solved 36,871 logs.
--backend PATH regenerates each norm and all four powers, using the executable
built from check_1229_height_two_norm_pairs.cpp with NTL, GMP and OpenMP.

--cofactor accepts the solver's logs-C.npz, its containing directory, or the
normalized .h2log archive. The compact archive uses the translated-circle decoder.
With the published cofactor receipt, a CPU replay checks the dense digest,
all pullbacks and split circles, and the exact index counts. The optional
backend verifies every projected exponent by field powering. --export FILE writes the per-label census as
CSV, compressed when the name ends in .gz. Without cofactor data the export
contains only the four flags and the part of the index supported on known primes.
"""
import argparse
from collections import Counter
import csv
import gzip
from hashlib import sha256
import json
from math import gcd, prod
import os
from pathlib import Path
import struct
import subprocess
from tempfile import TemporaryDirectory

from check_1229_height_two_norm_pairs import Q, SIZE, labels, load_json, model_parameters, require
from check_degree_1229 import COFACTOR, GROUP, KNOWN, PRIMES
from check_factor_base import DATA

RECORD = DATA/'degree-1229-height-two-primary-orders.json'


def known_indices():
    return [prod(p for j,p in enumerate(PRIMES) if mask & (1 << j)) for mask in range(16)]


def cofactor_exponents(path):
    if path.suffix == '.h2log':
        from check_1229_height_two_translation_compression import decode_archive

        return decode_archive(path)

    import numpy as np
    if path.is_dir():
        path = path/'logs-C.npz'
    with np.load(path,allow_pickle=False) as checkpoint:
        digits = checkpoint['value']
        require(str(checkpoint['kind']) == 'checked' and int(checkpoint['j']) == SIZE and
                digits.shape == (SIZE+1,43) and digits.dtype.kind == 'u' and
                int(digits.max()) < (1 << 22) and not digits[-1].any(), 'invalid cofactor checkpoint')
    exponents = [sum(int(digit) << (22*i) for i,digit in enumerate(row)) for row in digits[:-1]]
    require(exponents[0] == 1 and max(exponents) < COFACTOR, 'noncanonical cofactor exponent')
    return exponents


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--backend',type=Path)
    parser.add_argument('--threads',type=int,default=8)
    parser.add_argument('--cofactor',type=Path)
    parser.add_argument('--export',type=Path)
    args = parser.parse_args()
    if args.threads < 1:
        parser.error('use a positive thread count')

    data = json.loads(RECORD.read_text())
    label_bytes = labels()
    label_values = [t for t, in struct.iter_unpack('<I',label_bytes)]
    require(data['model'] == [6,246] and data['count'] == len(label_values) == SIZE and
            list(PRIMES) == data['prime_order'] and prod(PRIMES) == KNOWN and gcd(COFACTOR,KNOWN) == 1
            and sha256(label_bytes).hexdigest() == data['labels_sha256'], 'wrong model, prime list or ordering')
    flags = bytearray(SIZE)
    indices = []
    for i,label,mask in data['exceptions']:
        require(0 <= i < SIZE and label_values[i] == label and 0 < mask < 16, 'invalid exception')
        indices.append(i)
        flags[i] = mask
    require(indices == sorted(set(indices)) and sha256(flags).hexdigest() == data['flags_sha256'],
            'incorrect exception table')
    counts = [sum(bool(v & (1 << j)) for v in flags) for j in range(4)]
    require(counts == data['failed_by_prime'] and flags.count(0) == data['pass_all'] and flags[0] == 0,
            'incorrect pass counts or anchor')
    prime_data = load_json('degree-1229-height-two-radon-36871.json')
    with gzip.open(DATA/'degree-1229-height-two-radon-36871.bin.gz','rb') as stream:
        small = stream.read()
    require(len(small) == 2*SIZE and sha256(small).hexdigest() == prime_data['logs_le16_sha256'] and
            all((value == 0) == bool(flag & 1) for (value,),flag in zip(struct.iter_unpack('<H',small),flags)),
            'first prime differs from the solved logarithm table')

    exponents = cofactor_exponents(args.cofactor) if args.cofactor else None
    report_path=DATA/'degree-1229-height-two-cofactor.json'
    published=None
    if exponents is not None and report_path.is_file():
        published=json.loads(report_path.read_text())
        width=published['dense_width']
        dense_hash=sha256()
        for exponent in exponents:
            dense_hash.update(exponent.to_bytes(width,'little'))
        require(dense_hash.hexdigest()==published['dense_sha256'],'cofactor table differs from the published vector')
        if args.cofactor.suffix=='.h2log':
            require(sha256(args.cofactor.read_bytes()).hexdigest()==published['archive_sha256'],
                    'incorrect compact archive')
    if exponents is not None and not args.backend:
        require(published is not None,'a checked cofactor receipt or an original-field backend is required')
        from check_1229_height_two_cubic_census import circle_logs
        from check_1229_height_two_translated_circles import model
        circle_logs(exponents,COFACTOR,model())
        print('Verified all 262,656 pullbacks and 698,021 split-circle equations modulo the cofactor.')
    if args.backend:
        field, = [r for r in load_json('degree-1229-frobenius-models.json') if r['q'] == Q]
        params = model_parameters(field,data['model']) + list(PRIMES)
        with TemporaryDirectory() as tmp:
            work = Path(tmp)
            input_file,output = work/'labels.bin',work/'flags.bin'
            input_file.write_bytes(label_bytes)
            cmd = [args.backend.resolve(),'--orders',input_file,output]
            if exponents is not None:
                exponent_file = work/'exponents.bin'
                width = (COFACTOR.bit_length()+7)//8
                with exponent_file.open('wb') as stream:
                    for e in exponents:
                        stream.write(e.to_bytes(width,'little'))
                cmd.append(exponent_file)
            subprocess.run(cmd,input=' '.join(map(str,params))+'\n',text=True,check=True,
                           env=dict(os.environ,OMP_NUM_THREADS=str(args.threads)))
            require(output.read_bytes() == flags,'regenerated prime-index flags differ')

    print(f'{flags.count(0):,} of {SIZE:,} linear norms pass all four known prime-index tests.')
    print('Failures in increasing prime order: '+', '.join(map(str,counts))+'.')
    known = known_indices()
    if exponents is not None:
        # Every projected norm is a power of W0^K by the field checks above.
        # The norms generate H*, so W0^K then generates its order-C subgroup.
        index = [known[mask]*gcd(e,COFACTOR) for e,mask in zip(exponents,flags)]
        if published is not None:
            require(dict(Counter(index))=={int(k):v for k,v in published['indices'].items()},
                    'incorrect exact order census')
        print(f'{index.count(1):,} primitive norms across {len(set(index)):,} exact group indices.')
    if args.export:
        opener = gzip.open if args.export.suffix == '.gz' else open
        with opener(args.export,'wt',newline='') as stream:
            writer = csv.writer(stream)
            columns = ['row','trace','constant_norm','failure_mask','known_index']
            writer.writerow(columns+(['cofactor_gcd','index','order'] if exponents is not None else []))
            for i,(label,mask) in enumerate(zip(label_values,flags)):
                row = [i,*divmod(label,Q),mask,known[mask]]
                if exponents is not None:
                    row.extend([index[i]//known[mask],index[i],GROUP//index[i]])
                writer.writerow(row)


if __name__ == '__main__':
    main()
