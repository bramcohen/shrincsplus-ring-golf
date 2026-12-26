#!/usr/bin/env python3
"""Check the HT3 keygen fixture with independent integer and list operations.

SHA-256 is the deterministic test oracle. The default run checks a pinned
fixture. Optional comparisons accept a line for each HASH ending in two
hex fields (query and answer), and the 16 raw output bytes of a runner.
Only public test keys should be used for tracing.
"""
from __future__ import annotations

import argparse
from contextlib import ExitStack
from hashlib import sha256
from pathlib import Path
from struct import pack

from check_hypertree_2752 import visits

P = 131 * 2**121 - 33
MASK = 2**128 - 1
TEST_KEY = bytes(range(32))
TEST_PK = bytes.fromhex('cc4f46ba350f577fb184f3de2dafcc42')


class Oracle:
    def __init__(self, log=None, transcript=None):
        self.log = log
        self.transcript = transcript
        self.count = 0

    def __call__(self, header, *nodes):
        bits = sum((v >> 128) << j for j, v in enumerate(nodes))
        query = pack('<QQ', header + (bits << 40), 0)
        query += b''.join((v & MASK).to_bytes(16, 'little') for v in nodes)
        query = query.ljust(64, b'\0')
        answer = sha256(query).digest()
        if self.log is not None:
            actual = self.log.readline().split()[-2:]
            if actual != [query.hex(), answer.hex()]:
                raise ValueError(f'transcript mismatch at call {self.count}')
        if self.transcript is not None:
            self.transcript.write(query + answer)
        self.count += 1
        return answer


def reduced(answer, bits):
    return (int.from_bytes(answer[:16], 'little') % 2**bits +
            (int.from_bytes(answer[16:24], 'little') % 131) * 2**bits)


def endpoints(ask, sk):
    seed = int.from_bytes(sk[16:32], 'little')
    for g in range(35):
        n = min(12, 412 - 12*g)
        packet = b''.join(ask(0x3001 + (g << 16) + (q << 28), seed) for q in range(n+1))
        whole = int.from_bytes(packet, 'little')
        coeffs = [(whole // P**j) % P for j in range(2*n+1)]
        for i in range(n):
            leaf = 12*g + i
            ends = []
            for chain in range(22):
                x = 22*i + chain + 1
                node = sum(c * pow(x, j, P) for j, c in enumerate(coeffs)) % P
                for step in range(41 if chain == 0 else 42):
                    header = 0x3000 + (leaf << 16) + (chain << 28) + (step << 33)
                    pair = []
                    if chain >= 13:
                        p = visits(7, chain - 13, 41 - step)
                        first = 2*p if p < 7 else 13 + 2*(p-7)
                        pair = [ends[first], 0 if p == 6 else ends[first+1]]
                    node = reduced(ask(header, node, *pair), 121)
                ends.append(node)
            yield ends[-3:]


def scan(ask, triples):
    """Lazy first pass on the 412-leaf heap. The fixture must not need recovery."""
    moduli = (524288, 256, 128, 56, 32, 16, 16, 1, 1)
    limits = (1, 7183, 1492, 543, 263, 180, 144)
    root_reads = [0, 0]

    def produce(j):
        if j >= 412:
            lf = j - (100 if j < 512 else 512)
            for nonce in range(5):
                header = 0x3100 + (lf << 16) + (nonce << 33)
                yield reduced(ask(header, *triples[lf]), 120)
            return
        depth = j.bit_length() - 1
        cap = (limits[depth] if j < 128 else 140 if j < 206 else 14 if j < 256 else 13)
        modulus = 1 if j >= 103 else moduli[depth]
        header = 0x3200 + ((j - 2**depth) << 16) + ((8-depth) << 28)
        streams = (produce(2*j), produce(2*j+1))
        # Each bucket contains the older partners in order of arrival.
        buckets = ({}, {})
        for s in range(2*7183):
            side = s % 2
            item = next(streams[side], None)
            if item is None:
                return
            if j == 1:
                root_reads[side] += 1
            label = (item % 2**120) % modulus
            bucket = buckets[side].setdefault(label, [])
            if item in bucket:
                raise ValueError('fixture has twins and needs the second pass')
            bucket.append(item)
            for partner in buckets[1-side].get(label, []):
                pair = (partner, item) if side else (item, partner)
                if j == 1:
                    yield pair
                    return
                yield reduced(ask(header, *pair), 120)
                cap -= 1
                if cap == 0:
                    return

    chosen = next(produce(1), None)
    if chosen is None:
        raise ValueError('fixture exhausted the first pass')
    return chosen, tuple(root_reads)


def keygen(sk, ask):
    triples = list(endpoints(ask, sk))
    if ask.count != 380723:
        raise ValueError('wrong grouped prefix length')
    (x, y), reads = scan(ask, triples)
    digest = ask(0x80003200, x, y)
    for j in (0, 1):
        digest = ask(0x80003a00 + (j << 33), int.from_bytes(digest[:16], 'little'),
                     int.from_bytes(digest[16:], 'little'))
    residue = ((x >> 19) + (y >> 19)) % 5
    pk = residue + 5 * (int.from_bytes(digest, 'little') % (2**128 // 5))
    return pk.to_bytes(16, 'little'), reads


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--hash-log', type=Path, help='compare the full text trace of the runner')
    parser.add_argument('--pk', type=Path, help='compare the runner output')
    parser.add_argument('--transcript', type=Path, help='write binary query/answer pairs for replay')
    args = parser.parse_args()
    with ExitStack() as stack:
        log = stack.enter_context(args.hash_log.open()) if args.hash_log else None
        transcript = stack.enter_context(args.transcript.open('wb')) if args.transcript else None
        ask = Oracle(log, transcript)
        pk, reads = keygen(TEST_KEY, ask)
        if log and log.readline():
            raise ValueError('trailing HASH calls')
        if (pk, reads, ask.count) != (TEST_PK, (735, 734), 395523):
            raise ValueError('unexpected fixture')
        if args.pk and args.pk.read_bytes() != pk:
            raise ValueError('wrong output key')
        print(f'{pk.hex()}   {ask.count} blocks   root prefix lengths {reads}')


if __name__ == '__main__':
    main()
