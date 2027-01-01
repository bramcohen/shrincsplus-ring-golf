import Uniform2752ReaderProposal
import Uniform2752ReaderSuffix

/-! A prefix budget implies the guard succeeds at every actual choice.
The proof measures the saved ticks on the replay, without charging a
failed proposal or omitting a halted step. -/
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
variable {q : ℕ} (j : Query) (c : Proposal sz K) (v : Fin q → Snapshot sz K)
    (x : K × Coord → Label) (d : Tape q)

def ticksAt (n : ℕ) : ℕ :=
  if h : n < q then (proposed j c (v ⟨n,h⟩)).rate.k else 0

def PrefixBudget : Prop := ∀ n ≤ q, (∑ a ∈ range n, ticksAt j c v a) ≤ n

def balance (n : ℕ) := (state (policy x j (fun _ => c)) d v n).2

private theorem affordable (h : PrefixBudget j c v) (i : Fin q)
    (paid : balance j c v x d i.val + ∑ a ∈ range i.val, ticksAt j c v a = i.val) :
    (proposed j c (v i)).rate.k ≤ balance j c v x d i.val + 1 := by
  have next := h (i.val+1) i.isLt
  rw [sum_range_succ, show ticksAt j c v i.val = (proposed j c (v i)).rate.k
    from dif_pos i.isLt] at next
  omega

theorem balance_eq (h : PrefixBudget j c v) (n : ℕ) (hn : n ≤ q) :
    balance j c v x d n + ∑ a ∈ range n, ticksAt j c v a = n := by
  induction n with
  | zero => rw [range_zero, sum_empty]; rfl
  | succ n ih =>
    let i : Fin q := ⟨n,hn⟩
    have prev := ih (Nat.le_of_lt hn)
    have fits := affordable j c v x d h i prev
    have eq : balance j c v x d (n+1) =
        balance j c v x d n + 1 - (proposed j c (v i)).rate.k := by
      unfold balance
      rw [state_next (policy x j (fun _ => c)) d v i]
      change _ + 1 - (act j (fun _ => c) (balance j c v x d n) (v i)).rate.k = _
      rw [act_proposed j c _ _ fits]
      rfl
    rw [eq, sum_range_succ, show ticksAt j c v n = (proposed j c (v i)).rate.k from dif_pos hn]
    change (proposed j c (v i)).rate.k ≤ balance j c v x d n + 1 at fits
    omega

theorem choice_eq (h : PrefixBudget j c v) (i : Fin q) :
    traceChoices (policy x j (fun _ => c)) q d v () 0 i =
      guarded (proposed j c (v i)) :=
  act_proposed j c _ _ (affordable j c v x d h i (balance_eq j c v x d h i.val i.isLt.le))

end
end Uniform2754.Compiler.Tape.ReaderService
