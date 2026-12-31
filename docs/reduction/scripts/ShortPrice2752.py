"""Run with the same optional inventory parameters as FrontReplayPrice2752.py."""
from pathlib import Path
import runpy

state = runpy.run_path(str(Path(__file__).with_name('FrontReplayPrice2752.py')))
size, prices = state['size'], state['cache_prices']
image = '91aa568cd875c6378773701e7a852d6214424301'
small = '50e11beb72069d3c7454204fe23b4a314ee07e95'
speed = 'e26b605c14e993221cef2c4a08e3915de5367c5a'
groups = [
    ('image', image, 51858 + 68504, ['Alias29Images', 'SignImage2752',
       'SignerPayloadBlocks2752', 'ImageStreamFields2752', 'ImageStreamChunks2752']),
    ('alphabet', image, 12481, ['Alias29Alphabet', 'AlphabetRuns2752']),
    ('warm', small, 23319, ['WarmPolicyData2752']),
    ('header', small, 17155, ['Alias29HeaderTickets']),
]
seen = set(state['tables'] + state['transport'] + [state['codec'], 'Alias29CachedRows'] +
           [row[2] for row in state['families']])
gap = 1803537 - state['credit'] + state['spent']
if state['inventory']:
    cost = state['inventory']['cost']
    assert cost['Alias29Images'] == 51858
    assert all(cost[names[0]] == amount for _, _, amount, names in groups[1:])
for name, ref, debit, names in groups:
    assert seen.isdisjoint(names)
    seen.update(names)
    replacement = size(ref, names)
    gap -= debit - replacement
    print(name, debit, replacement, debit-replacement, gap)
extra = size(speed, ['MinimalReplay2752']) - size(small, ['MinimalReplay2752'])
assert extra == 1311
for overhead in (0, extra):
    for price in prices:
        left = gap + overhead + price - prices[0]
        print('suffix overhead, cache, route, gap', overhead, price, 2**25+left, left)
assert gap + prices[-1] - prices[0] == 971105
