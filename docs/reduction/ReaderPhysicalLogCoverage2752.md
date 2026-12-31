# Queue log coverage for the physical reader inventory

Checked the immediate children of the mounted buildq job directories
at 06:17 UTC on December 31. The search covered log names beginning
with ReaderPhysical, ReaderOwner or ReaderMenu. Source-only scan
directories were excluded.

Two logs matched the prefixes. Both are from
20261230T173545-primary-w18consol and both have sibling .olean files.
Neither module is one of the 53 committed inventory files at
d6e732d357 or at the worker branch tip.

| Log | Real s | User s | System s | Peak RSS B |
|---|---:|---:|---:|---:|
| ReaderOwnerIssue2752 | 10.64 | 3.44 | 5.67 | 7514652672 |
| ReaderOwnerTickets2752 | 57.21 | 4.19 | 5.61 | 6619807744 |

ReaderOwnerIssue2752 prints two axiom lists, each
[propext, Classical.choice, Quot.sound]. ReaderOwnerTickets2752
prints eight lists. Four are [propext] and four are
[propext, Classical.choice, Quot.sound]. The containing job reported
270 failures overall and skipped four additional ReaderOwner modules.

The name search yielded zero logs for the 53-file inventory.
Keep 2.8.1 and 2.9.1 at stage 2. Timing and RSS from these
two other modules cannot fill those cells. The scope is the
mounted job directories at the time checked. Historical jobs whose
logs have been removed are outside this observation.
