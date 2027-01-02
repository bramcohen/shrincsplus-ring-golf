"""Replay or stage the three non-frame late direct table encodings."""

import argparse
import base64
from functools import partial
import hashlib
from pathlib import Path
import random
import re
import sys

WIDTHS = {
    "LateDirectTables": {"heads": 28, "body": 21},
    "LateDirectLevelData": {"offsets": 15, "values": 23},
    "LateDirectAtomBank": {"body": 180},
}
FIELD = re.compile(rb"(?m)^  (\w+) j :=")
LITERAL = re.compile(rb"\b0x[0-9a-fA-F]{32,}\b")


def encode_planes(cells, width, unit, mode):
    mask = (1 << width) - 1
    predecessors = [0, *cells[:-1]]
    if mode == 1:
        cells = [(current - previous) & mask for current, previous in zip(cells, predecessors)]
    if mode == 2:
        cells = [current ^ previous for current, previous in zip(cells, predecessors)]

    encoded = bytearray()
    for shift in range(0, width, unit):
        if unit == 8:
            encoded.extend((cell >> shift) & 255 for cell in cells)
        else:
            for start in range(0, len(cells), 8):
                group = cells[start:start + 8]
                encoded.append(sum(((cell >> shift) & 1) << i for i, cell in enumerate(group)))
    return bytes(encoded)


def decode_planes(data, count, width, unit, mode):
    cells = [0] * count
    if unit == 8:
        for plane in range((width + 7) // 8):
            for i in range(count):
                cells[i] |= data[count * plane + i] << (8 * plane)
    else:
        stride = (count + 7) // 8
        for plane in range(width):
            for i in range(count):
                cells[i] |= ((data[stride * plane + i // 8] >> (i % 8)) & 1) << plane

    mask = (1 << width) - 1
    for i in range(1, count):
        if mode == 1:
            cells[i] = (cells[i] + cells[i - 1]) & mask
        if mode == 2:
            cells[i] ^= cells[i - 1]
    return sum(cell << (i * width) for i, cell in enumerate(cells))


def replay():
    digest = hashlib.sha256()
    samples = 0
    rng = random.Random(275208)
    for width in (15, 21, 23, 28, 180):
        for count in (1, 7, 8, 9, 32, 256):
            cap = (1 << width) - 1
            for cells in ([0] * count, [cap if i % 2 else 0 for i in range(count)],
                          [rng.getrandbits(width) for _ in range(count)]):
                value = sum(cell << (i * width) for i, cell in enumerate(cells))
                for unit in (1, 8):
                    for mode in (0, 1, 2):
                        encoded = encode_planes(cells, width, unit, mode)
                        if decode_planes(encoded, count, width, unit, mode) != value:
                            raise ValueError("plane round trip mismatch")
                        digest.update(len(encoded).to_bytes(4, "little"))
                        digest.update(encoded)
                        samples += 1
    print(f"plane_round_trips={samples} sha256={digest.hexdigest()}")


def literal(match, width, codec, pack):
    original = match[0]
    number = int(original, 16)
    nbytes = (number.bit_length() + 7) // 8
    raw = number.to_bytes(nbytes, "little")
    baseline = pack.pack_hex_literals(original.decode(), min_hex_digits=32)[0].encode()
    plain = b'(eval% (Alias29.Streams.decodeShort "' + codec.encode(raw, True)
    plain += f'" [{nbytes}]).headD 0)'.encode()
    best = min(baseline, plain, key=len)

    if width is not None:
        count = (number.bit_length() + width - 1) // width
        mask = (1 << width) - 1
        cells = [(number >> (width * i)) & mask for i in range(count)]
        for unit in (1, 8):
            for mode in (0, 1, 2):
                encoded = codec.encode(encode_planes(cells, width, unit, mode), True)
                recovered = codec.decode(base64.b85decode(encoded), True)
                if decode_planes(recovered, count, width, unit, mode) != number:
                    raise ValueError("packed literal round trip mismatch")
                candidate = b'(eval% Alias29.Streams.decodePlanes "' + encoded
                candidate += f'" {count} {width} {unit} {mode})'.encode()
                if len(candidate) < len(best):
                    best = candidate

    return original if best == baseline else best


def stage(source, output, codec_dir, packer):
    sys.path.insert(0, str(codec_dir.resolve()))
    sys.path.insert(0, str((packer / "generators").resolve()))
    import size_recode_2752 as codec
    import Base85PackR3 as pack

    output.mkdir()
    for name, widths in WIDTHS.items():
        # Only the known, generated data fields have numeral leaves.
        file = name + ".lean"
        data = (source / file).read_bytes()
        fields = list(FIELD.finditer(data))
        if not fields or {m[1].decode() for m in fields} != (
            set(widths) | ({"header"} if name == "LateDirectAtomBank" else set())
        ):
            raise ValueError(f"unexpected field layout in {file}")
        transformed = bytearray(data[:fields[0].start()])
        for i, field in enumerate(fields):
            end = fields[i + 1].start() if i + 1 < len(fields) else len(data)
            replace = partial(literal, width=widths.get(field[1].decode()), codec=codec, pack=pack)
            transformed.extend(LITERAL.sub(replace, data[field.start():end]))
        new = b"import ImageStreamCodec2752\n" + bytes(transformed)
        (output / file).write_bytes(new)
        old_r3 = pack.pack_hex_literals(data.decode(), min_hex_digits=32)[0].encode()
        new_r3 = pack.pack_hex_literals(new.decode(), min_hex_digits=32)[0].encode()
        digest = hashlib.sha256(new).hexdigest()
        print(f"{name} old_r3={len(old_r3)} new_r3={len(new_r3)} sha256={digest}", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stage", nargs="*", type=Path,
                        help="source, output overlay, size recoder directory, and packer checkout")
    args = parser.parse_args()
    if not args.stage:
        replay()
    elif len(args.stage) == 4:
        stage(*args.stage)
    else:
        parser.error("provide either no paths or all four staging paths")


if __name__ == "__main__":
    main()
