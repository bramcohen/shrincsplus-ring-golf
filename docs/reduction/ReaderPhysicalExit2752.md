# The first isolated owner return without a typed writer

Use the current A5 image and the namespace and opens of
SignLogA5Packed2752. The normalized seek need not have a valid
signing payload. Consequently noLaterTyped alone does not justify
taking the first return at that seek. The following replacement
uses the existing instruction certificates without assuming that
an arbitrary pack succeeds.

~~~lean
def TreeExit (s : MachineState) : Prop :=
  (∃ l : OwnerPath.Height, s.pc = OwnerPath.resume l) ∧
  (s.getReg .x10 = 0 ∨ s.getReg .x10 = 1)

theorem noLaterExit (g : Hash) (s : MachineState) (out : TreeExit s)
    (k : ℕ) (pos : 0 < k) :
    ¬ TreeExit (Issue.observe image g ownerStop k s).1

theorem exitUnique {s i j : MachineState} {g : Hash} {n m : ℕ}
    (l : Prefix image g ownerStop s i n)
    (r : Prefix image g ownerStop s j m)
    (ti : TreeExit i) (tj : TreeExit j) : i = j ∧ n = m
~~~

The three resume PCs are 0x7190, 0x7248 and 0x7300, precisely
the three Tree.link values by cases. Use the observation with
ownerStop, not an observer that keeps running through the failure
handler. Register 4 as a status value is not a completed return.
Ready.goodTotal already follows the refusal through dryRefused
to the zero return. The decision concerns status zero or one.

## Exclusion after a return

For zero use the four ordinary instructions of dryMiss in
SignLogA5OwnerCuts. The intermediate PCs are resume+4,
resume+12 and resume+16. The last PC is 0x8ce8. None is a
resume, by the three cases for each height. The final state
is stopped. For one use the three instructions of dryDispatch
in SignLogA5Packed. The first two PCs are resume+4 and
resume+12. The third is entry at that height and satisfies
Opening.Here by pathPC. The two private proofs just named can
be factored locally so that each of the prefix endpoints is
retained. No premise concerning the saved fields enters either.

From Here use the following closed set for the observation.

* Opening.Next, which includes Here, Pack.Safe and PC 0x136c.
* PC 0x74ac, 0x74b0, 0x74b4 or 0x74b8.
* A packedState u for some u.

Every member avoids all resume PCs, by nextAvoid in
SignLogA5Packed and numerical disjointness. Check closure on
an arbitrary state in this set, including one at which the
ordinary instruction would fail.

1. In Here use the four cases of Opening.lift_one in
   SignLogOwnerChecks. Use log_layout.opening to fetch in the
   actual image. Specifically in Checked.step take the alignment
   from the actual fetch, choose j from the offset, and decode
   with the actual CodeAt.fetch_at instead of legacy. Use
   checkWords_at with check.test. Since checkWord tests
   decodeInstruction followed by classify, the fetched instruction
   has a Micro and is not ECALL. For a successful ordinary step
   apply classify_sound and Here.next. A failed fetch or ordinary
   step leaves the observation at the stuck state.
2. For Pack.Safe apply the identical reversal of Pack.lift_one
   in SignLogPackStrip with strip_here, strip_length and strip_ok.
   Safe.next gives Safe again or PC 0x74ac. Neither checked
   window requires an assumption on the result bytes.
3. At 0x74ac use checked_on with tail_code, keeping both branches.
   At 0x74b0 the second instruction of TailCode is 0xebdf906f,
   a JAL to 0x136c with destination x0. At 0x74b4 clear x10
   and advance. At 0x74b8 set x5 to one and advance. In the
   latter case retain the invariant x10 = 0 on entry to 0x74b8
   so that the successor is packedState of that entry. Thus
   refine the 0x74b8 clause of the set above by x10 = 0.
   Alternatively include every state with PC 0x74bc and x5 = 1,
   since packed_fetch tests the PC alone for the instruction.
   For packedState use packed_fetch and Endpoint, and for
   0x136c use ownerStop. Both observations stay fixed.

Induct on fuel using the defining interpreter equation or
Canon.ordinary_step at each successful instruction. This proves
closure for every observed state starting in Here. Together
with the explicit prefixes above this proves noLaterExit for
all positive k. In the one branch split at k = 3 and use the
prefix at k−3 after that point. In the zero branch split at 4.

## Why this identifies the first exit

Repeat typedBound and typedUnique of ReaderPhysicalUnique with
TreeExit. If n < m, evaluating the first prefix at m−n and
the second at zero identifies the second state with the later
observation of the first. Apply noLaterExit. Reverse the roles
to conclude n = m, then apply ownerAt twice.

Even an earlier exit defined just by the observation is excluded.
For k < n use the deterministic split of the first component of
observe at k and n−k, equivalently the state recurrence for
selfRunUntil. This recurrence holds also at a stuck or stopped
state by stasis. If the state observed at k were a TreeExit,
noLaterExit there at n−k would contradict ti. Thus a prefix to
either Back 0 or Back 1 is already a certificate of the first
such return. No writer fields on that side are needed.
