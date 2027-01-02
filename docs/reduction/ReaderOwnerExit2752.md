# Use the actual mixed success interface

W21.190 updates ReaderOwnerJoin2752 at 93e89164d on the Lean
stack b2c124084. The synthetic success conclusion of
NonceMixedReached2752 at a6327dc84 has Live.PairedHit and
Back x.caller j 1 on the right. It does not give Typed j.
Use the exitUnique lemma of ReaderPhysicalExit2752 in that same
stack, with the identical common start and hash required before.

~~~lean
def Mixed (x : Paid) (i b : MachineState) (q : Hash) : Prop :=
  ∃ a j n, good q ownerStop (.leaf x.p) b j n ∧
    Live.PairedHit x a b i j ∧ Back x.caller j 1
~~~

For each right return, backPC gives a resume address and the
second projection gives the successful flag. These give TreeExit
on each side. Project the two Prefix proofs from good and apply
exitUnique. The remainder of Mixed.join uses only PairedHit.
Keep ModelRun.unique on the two typed runs in ReferenceRun.control.
The full vector equality input of mixedReturn remains separate
from the support equations used by referenceCells.
