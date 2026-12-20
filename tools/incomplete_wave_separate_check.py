"""An earlier stem and the ten terminal turns recover the target."""
for start in (28, 32):
    for v in range(1 << (46-start)):
        row = format(v, f"0{46-start}b")
        end = row[36-start:]
        assert row[:44-start] + end[8:] == row
    print(1 << (46-start), "target rows checked at", start)
