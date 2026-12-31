# Preserving the focused first decision

Conditional pass for ReaderNormalizedStart2752 §§1–5 at
`b4e60d4d9df1107927b2726f17cb2e6314c6848c`, with the physical
comparison and installation premises stated there. Here is a
way to keep the footprint argument independent of validation,
including on blocks without a first return.

## Focus inside the read predicate

Use ReaderMeasureOwnerNeed2752 and the focus of §2 in the
same namespace, with classical decidability. The predicate E
is static. It includes the row test at public calls.

~~~lean
variable {D : Finset Query} (R : MachineState → ℕ → Prop)
    (E : P → Query → Prop) (p : P) (s : MachineState)

def localHash (x : D → Ans) : Hash :=
  extend (D := D) p (focus (D := D) E p
    (fun j => x ((layoutDeep D).leaf.block p j)))

def localNeed (x : D → Ans) (d : D) : Prop :=
  (∃ j, (layoutDeep D).leaf.block p j = d) ∧ E p d.val ∧
    touched R (localHash E p x) s d.val

theorem local_replace (x y : D → Ans)
    (agree : ∀ d, localNeed R E p s x d → x d = y d) :
    (first R (localHash E p x) s ↔ first R (localHash E p y) s) ∧
    localNeed R E p s x = localNeed R E p s y
~~~

Prove Retained R for the two local hashes at s. At i with Live
and a query q in reads, first split on existence of an index
j whose block value is q. With no index both extensions vanish.
Otherwise substitute q and use on_row twice. Split the common E
test. If false both focused entries vanish. If true apply agree
to the block cell with witnesses j, reflexivity, the test and
the touched witness consisting of i, Live and the read. Now
first_retained proves the first conjunct. For the second apply
touched_eq to this same Retained proof and rewrite under the two
fixed tests. There is no termination assumption.

For the policy take entry p k equal to the selected b of §1 at
k.val and retry equal to zeroExit. In lastLayer use localNeed
at the current ownerCarry, keeping the clearAt guard. In
normalized use the same focus in ownerExitOne. Keep all upper
needs. On comparing two completions first derive equality of
clearAt and the carry from the upper records. In the enabled
case substitute that carry before local_replace. In the disabled
case both lastLayer summands at p are false. The replacement
and equality-of-footprint proofs use the respective conjuncts.
The earlier unfiltered Owner.need is not a substitute. This
footprint concerns the status decision only. The menu must
add its validated dependencies and the inactive block rule.

## Audit checks

The constructed record range starts at 5184, immediately after
the AtClear.fields half-open interval. Its last word starts at
5544, below the saved region starting at 6352. The last label
lane starts at 0x44000 + 32·511 + 16 = 0x47ff0, inside the zero
bank. Thus the zero load check includes both endpoints of the
largest row pair. The degree word at 5120 is untouched. Use
1150000 as the count from FreshCounters.

ReaderMeasureReturn.cut is exactly ownerStop. At a TreeExit,
a prior Hit or a prior prefix satisfying zeroExit would give a
second such exit at strictly smaller length. Conversely a Hit
itself has the required PC and register. This proves at_return
using exitUnique, including a zero return after a refusal.
The ordinal k in zeroExit is unused, so the exclusion holds
for every k required by At.

For controlOfHot the left Covered proof supplies the missing
pointer witness. Apply it at t = 0 or 1 for the parent of a
quarter. Its linked proof supplies a hot half via the left
membership equivalence. Transfer roots and both child equations
before applying extensionality to matchesPointer. Thus the
choice of an index is stable even when no right-side Realized
proof is available.

On the active branch the validated finite history supplies
every requested word. On the inactive branch the full focused
input is retained. Perform this split on the old record before
trying to infer activity at the comparison hash. A successful
but unvalidated synthetic exit still sets the mask decision.
It has no active menu. At an actual returned success the peer
observation and completed fills validate the synthetic trace,
so the validation test cannot introduce an extra loss there.
This audit leaves the first-pass probability bound open.
