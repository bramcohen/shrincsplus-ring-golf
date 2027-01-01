# Check retained walks directly from aggregate tables

W21.112 is a Python cross-check of W21.109, FrontRound2752
and W21.105. It changes no resource estimates. Run

~~~sh
python3 -I -B tools/replay_notes.py ReaderWalkAudit2752
~~~

The runner supplies the pinned FrontRound2752.py from
1c37db3f2. ReaderWalkAudit2752.py verifies that file's digest
and uses its walk and trial functions. The original retained
walk implementation and the reference rounding tests stay
unchanged. The only table inputs are the seven AggData files at
3ebc95883. The check does not load BinsData, gapTab, MainR
literals or mainTab.

Build the gap lists by collecting positive entries except at
size three and gap zero. Keep this exceptional entry in the
aggregate words themselves. Apply the existing erasure recurrence
and W21.109 product, extract the descending nonzero lows, and
run each rate and index using the reconstructed tables. Compare
unrounded words and totals after the individual ceilings against
the FrontRound digests. Compare the encoded three-walk blocks to
the published W21.105 digest. These are replay comparisons only.

The direct replay agrees at both FrontRound checkpoints for
all 600 walks. It also reproduces the width-three payload
of 273975 bytes, longest string 4945 bytes. SHA-256 in order
of unrounded words, rounded totals and block strings with LF

~~~
4e63d42fb586eefa0ee0828e3f5f7b20593740c32c49db8b755e5b708925e528
41a92f49774c106949b752693ed0f79cc11231cd423eeb5563cac0b854234b2e
d1d58e47d0391ccdfd189496d1da5e71d64dc9bfc6bae107bbcfc03f467f76f8
~~~

The check starts from supplied aggregates. It does not prove
those aggregates, test Lean evaluation sharing or supply a
kernel validation.
