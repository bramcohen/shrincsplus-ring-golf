import Uniform2752NonceSixChoice
import Uniform2752ReaderBalance

/-! NonceSixBids2752. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeter Outer.Joint.ExtMeterB
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
variable {sz : Sizes} {K : Type}
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Suffix

open Outer.Joint.ExtMeterB.Seed
namespace SixBids

variable {q : ℕ} (j : Query) {a b : Proposal sz K} (v : Fin q → Snapshot sz K)
    (x : K × Coord → Label) (d : Tape q)

theorem budget_iff (h : Better a b) : PrefixBudget j a v ↔ PrefixBudget j b v := by
  have eq : ticksAt j a v = ticksAt j b v := by
    funext i
    unfold ticksAt
    split
    · exact (proposed_ok j h _).ticks
    · rfl
  unfold PrefixBudget
  rw [eq]

theorem next_balance (c : Proposal sz K) (i : Fin q) :
    balance j c v x d (i.val + 1) =
      balance j c v x d i.val + 1 -
        (act j (fun _ => c) (balance j c v x d i.val) (v i)).rate.k := by
  unfold balance
  rw [state_next (policy x j (fun _ => c)) d v i]
  rfl

theorem common_balance (h : Better a b) :
    ∀ n ≤ q, balance j a v x d n = balance j b v x d n := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hn
    let i : Fin q := ⟨n,hn⟩
    rw [next_balance j v x d a i, next_balance j v x d b i]
    have eq : balance j a v x d i.val = balance j b v x d i.val := ih i.isLt.le
    rw [eq,(act_ok j h (balance j b v x d i.val) (v i)).ticks]

abbrev choice (c : Proposal sz K) (i : Fin q) :=
  traceChoices (policy x j (fun _ => c)) q d v () 0 i

theorem choice_ok (h : Better a b) (i : Fin q) :
    Gains (choice j v x d a i) (choice j v x d b i) := by
  change Gains (act j (fun _ => a) (balance j a v x d i.val) (v i))
    (act j (fun _ => b) (balance j b v x d i.val) (v i))
  rw [common_balance j v x d h i.val i.isLt.le]
  exact act_ok j h _ _

theorem onIndices (h : Better a b) (s : Finset (Fin q)) :
    (∑ i ∈ s, (choice j v x d a i).rate.fee) ≤
      (∑ i ∈ s, (choice j v x d b i).rate.fee) ∧
    ((∃ i ∈ s, (choice j v x d a i).mark (d i)) ↔
      ∃ i ∈ s, (choice j v x d b i).mark (d i)) := by
  refine ⟨sum_le_sum fun i _ => (choice_ok j v x d h i).fee, ?_⟩
  exact exists_congr fun i => by rw [(choice_ok j v x d h i).mark]

#print axioms onIndices

theorem suffix_ok (h : Better a b) :
    (∑ i : Fin (q-4), (choice j v x d a (idx i)).rate.fee) ≤
      (∑ i : Fin (q-4), (choice j v x d b (idx i)).rate.fee) ∧
    ((∃ i : Fin (q-4), (choice j v x d a (idx i)).mark (d (idx i))) ↔
      ∃ i : Fin (q-4), (choice j v x d b (idx i)).mark (d (idx i))) := by
  constructor
  · exact sum_le_sum fun i _ => (choice_ok j v x d h (idx i)).fee
  · exact exists_congr fun i => by rw [(choice_ok j v x d h (idx i)).mark]

#print axioms budget_iff
#print axioms next_balance
#print axioms common_balance
#print axioms choice_ok
#print axioms suffix_ok
end SixBids
end
end Uniform2754.Compiler.Tape.ReaderService
