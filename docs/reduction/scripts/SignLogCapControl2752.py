"""Check the root exit against callback-control registers and memory."""

scratch = {1, 4, 8, 9, 13, 14, 15, 16, 17, 18, 20, 21, 22, 23}
assert scratch.isdisjoint({2, 3, 26})
cursor = 0x101040 + 24
assert cursor == 0x101058
assert cursor not in {0x100000, 0x18f0, *range(4320, 4360, 8)}
print("3 control registers, 7 memory addresses")
