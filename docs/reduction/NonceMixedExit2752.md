# First exit at the isolated reader

Transcription of ReaderPhysicalExit2752 at 62e02bb5d for A5.
Use its TreeExit, noLaterExit and exitUnique statements verbatim.
For Ordered use the following specializations with the same image and cut.

~~~lean
theorem atOne {h : Hash} {s i : MachineState} {n : ℕ}
    (path : Prefix image h ownerStop s i n)
    (pc : ∃ l : Height, i.pc = resume l) (one : i.getReg .x10 = 1) :
    At zeroExit h s n

theorem noHit {h : Hash} {s i : MachineState} {n : ℕ}
    (path : Prefix image h ownerStop s i n)
    (pc : ∃ l : Height, i.pc = resume l) (zero : i.getReg .x10 = 0) :
    ¬ first zeroExit h s
~~~

Move FinalDry to OwnerCuts and strengthen away to exclude every
resume PC. The step rule already takes this condition. Compose
four such steps in dryMiss and retain the old dispatch proof.
For the typed application project the PC of the typed entry.

For each checked window factor the fetch argument to take a
source CodeAt and destination CodeAt. Derive classification
before taking an ordinary step. Specialize to the installed image
as both source and destination. In Canon.cases_of use stuck_end
for stasis and exclude hash by classification. The ordinary case
gives Next or the strip exit by the existing control checks.
At the tail use the second variant in ReaderPhysicalExit2752,
allowing every state at 0x74bc with x5 one. The intermediate
instruction at 0x74b8 sets this register regardless of x10.
Use Prefix.ordinary and checked_on to peel these steps, and
Prefix.finish for stopped states. This proves closure by fuel
induction. Apply the prefix split and uniqueness proof of that paper.

At one the supplied prefix witnesses Hit. Any earlier Hit or
zeroExit with a prefix is a TreeExit and exitUnique equates
the times, contradicting strict inequality. At zero any witness
to first gives a Hit, hence exitUnique equates the states and
forces zero equal to one. Thus checkedNone applies at zero.
At one, given upper, coverage of endpoint and validation of all
prefix reads against that endpoint, resultAt transports the
last two facts into Checked. Then checkedAt and resultAt identify
the returned snapshot. This step assumes no typing of the peer.
