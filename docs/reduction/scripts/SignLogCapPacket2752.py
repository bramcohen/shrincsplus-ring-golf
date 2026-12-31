"""Compare live and canonical row packets for all coordinate axes."""


def check():
    limits = (512, 992, 512, 412)
    shifts = (0, 9, 19, 28, 37)
    left = (1 << 127) + 123
    right = (1 << 67) + 456
    count = 0
    for axis, limit in enumerate(limits):
        for x in range(limit):
            coords = [top-1 for top in limits]
            coords[axis] = x
            pos = sum(z << k for z, k in zip(coords, shifts))
            for i, leaf in enumerate(coords):
                normalized = (pos >> shifts[i]) << shifts[i]
                assert normalized >> shifts[i+1] == pos >> shifts[i+1]
                tag = 4 + 256*i
                assert (leaf << 12 | tag) == 4096*leaf + tag
                packet = [leaf << 12 | tag, normalized >> shifts[i+1]]
                for record in (left, right):
                    packet.extend([record % 2**64, record >> 64])
                raw = b"".join(z.to_bytes(8, "little") for z in packet + [0, 0])
                assert int.from_bytes(raw[16:48], "little") == left + (right << 128)
                count += 1
    print(count, "packet checks")


if __name__ == "__main__":
    check()
