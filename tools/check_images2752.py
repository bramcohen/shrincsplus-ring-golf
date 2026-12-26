#!/usr/bin/env python3
"""Test the three exported RV64 images with deterministic public inputs.

Run the four representative profiles by default, or pass --count N for cases
0 through N-1. The SHA-256 oracle and these samples are for regression testing.
They do not implement the competition's distribution over random oracles.
"""
import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import math
from pathlib import Path
import statistics
import subprocess
import tempfile

PROFILES = {0: 2, 1: 0, 16: 1, 17: 3}
FIXTURE_PK = bytes.fromhex('cc4f46ba350f577fb184f3de2dafcc42')
FIXTURE_SIG = 'b9042044ad1f66e60feddacbcdc9faa0042650ac28e2ac49bf417116970fbb85'


def fixture(index):
    if index == 0:
        return bytes(range(32)), bytes(range(32, 64))
    tag = f'SHRINCS+ RV64 2752 vector {index}'.encode('ascii')
    return hashlib.sha256(tag + b' key').digest(), hashlib.sha256(tag + b' message').digest()


def changed(b):
    return bytes([b[0] ^ 1]) + b[1:]


def run_case(args, index):
    key, message = fixture(index)
    row = {'case': index}

    def run(kind, *options, expected='success'):
        cmd = [args.runner, kind, args.images / (kind + '.bin'), args.images / (kind + '.data'),
               *options]
        result = json.loads(subprocess.check_output(cmd))
        if result['reason'] != expected or result['cycles'] >= 2**36:
            raise ValueError(f'case {index} {kind}: expected {expected}, got {result}')
        if kind == 'verify' and (result['cycles'] > 550400 or result['compressions'] > 2257):
            raise ValueError(f'case {index}: verification limit exceeded, {result}')
        return result

    def verify(pk, msg, sig, *options, expected='success'):
        return run('verify', '--pk', pk.hex(), '--message', msg.hex(), '--signature', sig.hex(),
                   *options, expected=expected)

    with tempfile.TemporaryDirectory() as tmp:
        d = Path(tmp)
        pub, signature, mem = d/'pk', d/'sig', d/'dump'
        row['keygen'] = run('keygen', '--secret', key.hex(), '--out', pub)
        row['sign'] = run('sign', '--secret', key.hex(), '--message', message.hex(),
                          '--out', signature)
        pk, sig = pub.read_bytes(), signature.read_bytes()
        if len(pk) != 16 or len(sig) != 2752:
            raise ValueError(f'case {index}: output length mismatch')
        if index == 0 and (pk != FIXTURE_PK or hashlib.sha256(sig).hexdigest() != FIXTURE_SIG):
            raise ValueError('case 0: public test vector mismatch')
        row['verify'] = verify(pk, message, sig, '--dump', mem)
        if row['verify']['compressions'] != 2257:
            raise ValueError(f'case {index}: expected exactly 2257 blocks on the accepting path')
        with mem.open('rb') as f:
            f.seek(4392)  # VerifierImageCode.position
            profile = int.from_bytes(f.read(8), 'little')
        if profile not in range(4) or profile != PROFILES.get(index, profile):
            raise ValueError(f'case {index}: unexpected profile {profile}')
        row['profile'] = profile
        row['changed'] = {
            'pk': verify(changed(pk), message, sig, expected='halt-nonzero')['reason'],
            'message': verify(pk, changed(message), sig, expected='halt-nonzero')['reason'],
            'sig': verify(pk, message, changed(sig), expected='halt-nonzero')['reason'],
        }
        if args.keep:
            store = args.keep / str(index)
            store.mkdir(exist_ok=True, parents=True)
            for name, value in [('pk', pk), ('sig', sig), ('message', message), ('test-key', key)]:
                (store / name).write_bytes(value)
        row['pass'] = True
        return row


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('runner', type=Path)
    parser.add_argument('images', type=Path, help='directory from export_images2752.lean')
    parser.add_argument('--count', type=int)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--keep', type=Path, help='save the public inputs and outputs by case')
    parser.add_argument('--jsonl', type=Path, help='save per-case results')
    args = parser.parse_args()
    if args.jobs <= 0 or (args.count is not None and args.count <= 0):
        parser.error('count and jobs must be positive')
    args.runner = args.runner.resolve()
    cases = range(args.count) if args.count is not None else sorted(PROFILES)
    with ThreadPoolExecutor(max_workers=args.jobs) as workers:
        rows = list(workers.map(lambda i: run_case(args, i), cases))
    if args.jsonl:
        args.jsonl.write_text(''.join(json.dumps(r, sort_keys=True) + '\n' for r in rows))
    print(f'{len(rows)} honest runs accepted, {3*len(rows)} modified inputs rejected')
    print('Profile counts', sorted(Counter(r['profile'] for r in rows).items()))
    cycles = [r['verify']['cycles'] for r in rows]
    print(f'Verification used 2257 blocks and {min(cycles)} to {max(cycles)} cycles')
    for kind, budget in [('keygen', 395263), ('sign', 3744996)]:
        values = [r[kind]['compressions'] for r in rows]
        # Descriptive sample statistic only. Shift before exponentiating to avoid overflow.
        top = max(values)
        moment = statistics.mean(2**(16*(v-top)/budget) for v in values)
        equiv = top + budget/16 * math.log2(moment)
        print(f'{kind} sample mean {statistics.mean(values):.1f}, '
              f'exponential equivalent {equiv:.1f} blocks, budget parameter {budget}')


if __name__ == '__main__':
    main()
