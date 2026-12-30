"""Check the closed envelope at all breakpoints and the exact cost ceilings."""
starts = (0, 4, 8, 32, 128, 512, 1984)
slopes = (11800, 2540, 1250, 350, 105, 9)
values = [0]
for lo, hi, slope in zip(starts, starts[1:], slopes):
    values.append(values[-1] + slope*(hi-lo))
assert values[:-1] == [0,47200,57360,87360,120960,161280]
assert 0xc0000+72*values[-1] <= 0xfcf000
for count, cut, depth in ((1024,512,8),(1984,1024,9)):
    assert count//2 <= cut < count
    assert cut == 1 << (depth+1)
    assert 13+18*depth+6 in (163,181)
    assert 403+74*(count-1) in (76105,147145)
print(values, hex(0xc0000+72*values[-1]))
