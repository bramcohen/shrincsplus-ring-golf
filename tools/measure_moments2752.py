"""Sample honest RV64 charges separately for each public test key.

Each trial uses a pseudorandom message and, by default, a new seeded
SHA-256 test function. This is a diagnostic, not a random-oracle bound.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import json
import math
from pathlib import Path
import secrets
import statistics
import subprocess
import tempfile

BUDGETS = {'keygen': 395263, 'sign': 3744996}
KEYS = {
    'sequence': bytes(range(32)),
    'zero': bytes(32),
    'ones': bytes([255]) * 32,
    'digest': hashlib.sha256(b'SHRINCS+ RV64 2752 vector 1 key').digest(),
}


def inputs(seed, key, index):
    # Domain separate the message and oracle, including across keys.
    prefix = b'SHRINCS+ 2752 moments v1' + seed + key + index.to_bytes(8, 'big')
    return (hashlib.sha256(prefix + b' message').digest(),
            hashlib.sha256(prefix + b' oracle').digest())


def trial(runner, images, seed, name, index, fixed):
    key = KEYS[name]
    message, oracle = inputs(seed, key, index)
    row = dict(key=name, index=index, seed=seed.hex(), fixed_oracle=fixed)

    def run(kind, *options):
        cmd = [runner, kind, images / (kind + '.bin'), images / (kind + '.data'), *options]
        if not fixed:
            cmd.extend(['--oracle-seed', oracle.hex()])
        result = json.loads(subprocess.check_output(cmd))
        if (result['program'] != kind or result['reason'] in ('step-limit', 'breakpoint')
                or result['cycles'] >= 2**36):
            raise ValueError(f'Incomplete trial {name} {index}: {result}')
        row[kind] = {k: result[k] for k in ('reason', 'cycles', 'compressions')}
        if 'output_sha256' in result:
            row[kind]['output_sha256'] = result['output_sha256']
        return result['reason'] == 'success'

    # Programs.lean charges failed programs and leaves unreached charges at zero.
    with tempfile.TemporaryDirectory() as tmp:
        pk, sig = Path(tmp) / 'pk', Path(tmp) / 'sig'
        if run('keygen', '--secret', key.hex(), '--out', pk):
            if run('sign', '--secret', key.hex(), '--message', message.hex(), '--out', sig):
                if pk.stat().st_size != 16 or sig.stat().st_size != 2752:
                    raise ValueError('Wrong output length')
                run('verify', '--message', message.hex(), '--pk', '@' + str(pk),
                    '--signature', '@' + str(sig))
    return row


def measure(counts, budget):
    # Shift by max exponent before summation even for extreme costs.
    top = max(counts)
    weights = [2.0 ** (16 * (n - top) / budget) for n in counts]
    scale = budget / (16 * math.log(2))
    mean = statistics.mean(weights)
    equiv = top + scale * math.log(mean)
    se = (scale * statistics.stdev(weights) / (math.sqrt(len(weights)) * mean)
          if len(weights) > 1 else None)
    return dict(log2_moment=16 * equiv / budget, n=len(counts), mean=statistics.mean(counts),
                minimum=min(counts), maximum=top,
                equivalent=equiv, excess=equiv - budget, se=se,
                largest_share=1 / math.fsum(weights))


def per_key(rows):
    """Retain all charges, including zero for an unreached signer."""
    for key in dict.fromkeys(r['key'] for r in rows):
        group = [r for r in rows if r['key'] == key]
        accepted = sum(r.get('verify', {}).get('reason') == 'success' for r in group)
        result = dict(key=key, accepted=accepted, trials=len(group))
        for kind, budget in BUDGETS.items():
            values = [r[kind]['compressions'] if kind in r else 0 for r in group]
            result[kind] = measure(values, budget)
        yield result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('runner', type=Path)
    parser.add_argument('images', type=Path)
    parser.add_argument('--key', choices=KEYS, action='append')
    parser.add_argument('--count', type=int, default=4, help='trials per key')
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--seed', type=bytes.fromhex, help='32-byte public sample seed in hex, otherwise random')
    parser.add_argument('--fixed-oracle', action='store_true', help='use plain SHA-256 throughout')
    parser.add_argument('--jsonl', type=Path, required=True, help='new output file for all rows')
    args = parser.parse_args()
    seed = args.seed if args.seed is not None else secrets.token_bytes(32)
    names = args.key or list(KEYS)
    if len(seed) != 32 or not 1 <= args.count <= 2**64 or args.jobs < 1 or len(set(names)) != len(names):
        parser.error('need a 32-byte seed, positive count and jobs, and distinct keys')
    print('Public seed', seed.hex(), flush=True)
    runner = args.runner.resolve()

    def sample(pair):
        return trial(runner, args.images, seed, *pair, args.fixed_oracle)

    cases = ((name, i) for i in range(args.count) for name in names)
    rows = []
    with args.jsonl.open('x') as out, ThreadPoolExecutor(max_workers=args.jobs) as workers:
        for row in workers.map(sample, cases):
            out.write(json.dumps(row, sort_keys=True) + '\n')
            out.flush()
            rows.append(row)
    for result in per_key(rows):
        print(json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
