"""Look up quartic norms in the complete degree-1229 Seroussi pencil, using the Python standard library."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import struct


DATA = Path(__file__).resolve().parents[1]/'data'


def lookup(wanted):
    system = json.loads((DATA/'degree-1229-seroussi-cubic-fibre-system.json').read_text())
    receipt = json.loads((DATA/'degree-1229-seroussi-all-quartic-orders.json').read_text())
    masks = gzip.decompress((DATA/receipt['masks_file']).read_bytes())
    logs = gzip.decompress((DATA/receipt['logs_file']).read_bytes())
    count = system['unknown']
    if (len(masks)!=8*count or sha256(masks).hexdigest()!=system['repaired']['square_sha256']['masks']
            or logs[:8]!=struct.pack('<4sI',b'SCFA',count) or len(logs)!=8+118*count
            or sha256(logs).hexdigest()!=receipt['logs_sha256']):
        raise ValueError('archive length, mask ordering or cofactor logarithm digest does not match')
    found = {}
    for i,(mask,) in enumerate(struct.iter_unpack('<Q',masks)):
        if mask in wanted:
            start = 8+118*i
            found[mask] = {'mask':hex(mask),'column':i,
                           'cofactor_log':str(int.from_bytes(logs[start:start+118],'little')),
                           'group_index':receipt['exceptional_indices'].get(hex(mask),1)}
    return found


if __name__=='__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('mask',nargs='+',type=lambda x:int(x,0),help='monic quartic in packed ten-bit coefficients')
    args = parser.parse_args()
    found = lookup(set(args.mask))
    for m in args.mask:
        if m not in found:
            parser.exit(1,f'{hex(m)} is outside the quartic pencil.\n')
        print(json.dumps(found[m]))
