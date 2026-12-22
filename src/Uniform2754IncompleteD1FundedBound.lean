import Uniform2754IncompleteD1Funding
import Uniform2754IncompleteD1Terminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 18000
set_option Elab.async false
open OrbitLimits
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Stem.D1


open LateCount.Full.Alive LateCount.Full.Alive.Prefix
variable {q : ℕ} {j : Fin 44} {k : Fin 3} {a : RouteCase q j} {z : ℕ × ℕ}
variable {w : Funding q} {u : LateCount.Full.Alive.Prefix.Frame q j.val}

theorem Funded.terminal (h : Funded k a w (j.val+1) u) (pos : 0 < rawCharge k a z) :
    rawCharge k a z ≤ u.factor * payout z u.state := by
  obtain ⟨hi,late⟩ := paidBound (rawPositive pos).1 w.pick h.seen
  have sub : recipients k a w ⊆ recent k a := by
    intro i hit
    obtain ⟨nz,lt⟩ := late i hit
    change 0 < lastDates k a i at nz
    change j.val < lastDates k a i + 8 at lt
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    unfold firstDate
    split <;> omega
  have fees : extraCost k a (recipients k a w) ≤ ∏ i, (w.fee i : ℚ) :=
    finalStored k a _ u.H w.fee h.hit h.stored h.positive
  have nn : 0 ≤ w.price := (accrued_nn _ _ _).trans h.rank.rank.cost
  refine (rawTerminal pos h.rank h.seen sub hi).trans (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left fees nn).trans h.budget) ?_)
  unfold payout
  split <;> norm_num

def supported (k : Fin 3) (j : Fin 44) (z : ℕ × ℕ) (t : ℕ) (u : LateCount.Full.Alive.Prefix.Frame q j.val) :=
  0 ≤ u.factor ∧ ∃ w : Funding q, ∀ x y b, 0 < classBill k j q z b x y →
    LateCount.Full.Alive.Prefix.Frame.holds t u x y b → Funded (j:=j) k (x.1,fun i => (y i).1,b) w t u

theorem supportedStart (k : Fin 3) (j : Fin 44) (z : ℕ × ℕ)
    (o : Fin (Event.width k)) (S : Finset (Fin q)) :
    supported k j z 0 (LateCount.Full.Alive.Prefix.Frame.first k o S) :=
  ⟨zero_le_one,initialFunding q,fun x y b _ h => fundedRoot k o S x y b h.1 h.2.1⟩

theorem supportedDone (ok : supported k j z (j.val+1) u)
    (x : Ticket) (y : Fin q → Ticket) (px : u.P x) (hy : Uniform2754.HighSource.history u.H y) :
    classBill k j q z u.prefixTrace x y ≤ u.factor * payout z u.state := by
  obtain ⟨nn,w,h⟩ := ok
  rcases le_or_gt (classBill k j q z u.prefixTrace x y) 0 with le|pos
  · apply le.trans (mul_nonneg nn _)
    unfold payout
    split <;> norm_num
  exact (h x y u.prefixTrace pos ⟨px,hy,fun _ _ => rfl⟩).terminal pos

#print axioms supportedDone
#print axioms supportedStart
end Stem.D1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
