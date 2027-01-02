# Physical center sets in the prefix argument (6.2.2.11)

Let a be a block start and E the union of leave sets at turns
a through a+3. Every l in C(a) outside E stays centered through
a+4. Otherwise the first loss of center would put l in E.
Formally induct on the number of turns, using the leave
definition at the last step. Apply first_exclusion with the
actual E and its cardinal cap. This charges no arrival which
leaves during the block as an additional entering survivor.

For an early request at s in [a,a+4), any label in C(a+4)
is either already in C(s) or belongs to arrive t for some
s ≤ t < a+4. Indeed apply balance at s for a+4−s turns and
read the left union. In the second case use the record
(label,t,none). Thus later_slot needs tie separation only at s
and a common frame only for strictly later arrivals through
a+3. For s ≥ a+4 use Ordinary.excludes directly. These
claims hold with tape positions and directions given by the
original Event.path and target positions at the stated dates.
They do not extend an unverified frame to date 45.
