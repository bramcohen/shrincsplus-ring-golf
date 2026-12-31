# Normalized owner start in the log image

Transcribe ReaderNormalizedStart2752 §1 at b4e60d4d9. In A5
with the names of SignLogA5Seek2752 and SignLogA5Offers2752
use the following target.

~~~lean
theorem isolatedStart (p : Place) (y : ℕ) (hy : y < 2^64)
    (input : ShrincsGolf.Input legacy2752.sizes .sign) :
    ∃ S b : MachineState,
      SearchStart (Attached.Route.height p) S b ∧ OfferAt p b ∧
      (b.getMem 0x18f0).toNat = y ∧ LogCap.HasCounts b ∧
      FreshCounters b ∧
      Stores.Owner.LogRows.JoinHeaders.Installed (Attached.Route.height p) b ∧
      Stores.Menu.High (initialState legacy2752 .sign input) b ∧
      (∀ a : Word, 0x44000 ≤ a.toNat → a.toNat < 0x48000 → b.getMem a = 0) ∧
      b.getMem 5120 = 0
~~~

**Count bank and reset.** Apply Counts.run at initialMachine
with PC 4332, using its identically zero memory. Apply Narrow.run
at Done.pc and allCounts.from_rows with the reflexive final frame.
Fix the resulting C. Define S with zero registers, PC 0, and
memory agreeing with C on [0x10000,0x40000), the loaded input
on [0xff6000,∞), and otherwise zero except 4320, 4328, 4376 and
0x18f0 storing pos p, the first index, the route height value and
y respectively. The first interval suffices for allCounts.preserve
by CountCell.bounds. The second is exactly High. At 5120 the word
is zero, so MenuMiss.degree is zero at both indices. Apply
Parameters.of_loaded. The offer fields and y follow by the position
bound, index bound and hy. No random choice occurs here.

**Metadata.** Define u with PC 0x6d8c, x2 = 0x18d0, x19 = 0x44000,
x26 = 2^n where n is the height value, and other registers zero.
At a word equal to RingMeta.slot i for i below 46 use RingMeta.item
S i. Else use S. The slot formula gives injectivity and the
interval [5184,5552). Thus all field, retry, history, saved and
input storage requirements of AtClear follow by range exclusion.
For retry split off the eight listed addresses and the high region.
For the Row2.Output witness take u. At offsets 0,8,16 the field
and sibling sources lie in [8192,10000), destinations in
[0x70018,0x70480). All these addresses have zero memory by the
two definitions. Use src_nat and dst_nat with i below 44 in the
sibling case. At the label addresses the source and destination
are definitionally equal by x19. The other frame is reflexive.
The whole interval [0x44000,0x48000) is still zero.

**Dispatch.** Apply seekHeaders at the constant zero hash to S
and u. Keep SearchStart, KeptCopy, FreshCounters and the installed
headers. Use ready.fields at both offer words and at 5120,
ready.saved at 0x18f0, and ready.retry for High. Transfer counts
by storage on CountCell.bounds. Use KeptCopy.labels for the zero
bank. This produces b without any hypothesis about a payment or
a reached callback. Actual callback comparison is a separate step.
