# Age table: hit multipliers by cohort

This note defines the age of the free suffix after a release and the hit count it implies, and tabulates the per-site-bit upper multipliers (in units of 1/2048) for each cohort at early and late degree, from the direct enumeration in `d03_slot_check.py` (not in the public tree). It then states how the rates are applied per label and at the terminal guard. [BLOCK_STATE.md](BLOCK_STATE.md) cites it.

**Target.** This note concerns the few-time-signature price lines, which the 2,753 line and the 2,752 candidate both keep; the checklist files it under no single item of section 2.1 ([CHECKLIST.md](CHECKLIST.md)): it is the age table cited by [BLOCK_STATE.md](BLOCK_STATE.md), whose block form the Warm and Terminal parts of `retained` (item 2.1.2) use (docs/SKELETON.md:1931-1932). Terms: [docs/GLOSSARY.md](GLOSSARY.md).

Release from cohort x at block slot s leaves its outgoing bit fixed. At slot h, j blocks later, the age of the free suffix is 4j+h−s−1. For signed initial gap d, length m=2^age and target suffix t, the number of hits to offset v is the count of residues v−md+t modulo 2049 in [0,m). Divide by 2m for a specified outgoing bit, m for the terminal guard. Test both ordinary aliases ±1024 and the outer −1023(1−2(t mod 2)), and use ±1024, ±512, ±513 for the guard. The direct enumeration in d03_slot_check.py gives the following per-site-bit upper multipliers in units of 1/2048 after the prepaid factors have been divided out.

| Cohort | Early | Late |
|---|---:|---:|
| x | 0 | 0 |
| y ordinary | 0 | 1 |
| y retained alias | 0 | 2 |
| y retained outer | 4 | 4 |
| z ordinary | 1 | 1 |
| z retained alias | 2 | 1 |
| z retained outer | 4 | 1 |

Only s=0, gap 4, h=1 can supply early y. Designate the earliest outer as retained, so every other outer has s>0. In z late the minimum age is 10. Retain the first mandatory inner's alias only if present. For a paired cohort with at least two remaining labels use both retained rates. With only one, use outer rates, which dominate either. A class with aliases and no pairs has one retained alias. These rates are applied to the whole coefficient polynomial for each label before extracting early and late degrees. At the guard only one y can influence any site, from s=0 and gap 4. Its per-site allowance is 16/2048. In z use 4/2048, doubled on at most the retained outer and alias. For each distinguished label with multiplier m, calculate the enlarged expectation as m times inclusion minus (m−1) times exclusion by affinity. The final repair fee continues to use the separate z witness rates.
