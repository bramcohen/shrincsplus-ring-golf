import Uniform2754OrdinaryHistoryProbePickAdjSeat
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Assignment Signed

/-- Place the exempt late owner first. The remaining rows run from
    the strongest unselected fees to early-only and finally late fees. -/
def schedule (q n d e r i : ℕ) : ℕ :=
  if i=0 then 12 else
    if d>12 ∨ e>12 then max 104 (32+6*(q-1))
    else if n-i ≤ e then 104 else if n-i < d+e-r then 170 else 256

theorem protectedBound {n q : ℕ} (small : n ≤ q) (size : q ≤ 28)
    (d e r : ℕ) (i : Fin n) :
    reserveAt n true i.val ≤ schedule q n d e r i.val := by
  unfold schedule reserveAt
  by_cases head : i.val=0
  · simp [head]
  simp only [head,and_false,if_false]
  split_ifs <;> omega

def quoted (k : ℕ) (f : Bool → ℚ) (w : ℚ × Cost) :=
  0 ≤ f false ∧ 0 ≤ f true ∧ 0 ≤ w.1 ∧
  f false ≤ w.1*w.2.1 ∧ (k:ℚ)*f true ≤ w.1*w.2.1 ∧ f true ≤ w.1*w.2.2

theorem scheduledCover {n q : ℕ} (small : n ≤ q) (size : q ≤ 28)
    (d e r : ℕ) (fee : Fin n → Bool → ℚ) (K : Fin n → ℚ × Cost)
    (ok : ∀ i,quoted (schedule q n d e r i.val) (fee i) (K i)) :
    List.Forall₂ Covers (netList true fee) (List.ofFn K) := by
  apply indexedCover
  intro i
  obtain ⟨lo,hi,w,left,pad,right⟩ := ok i
  have fewer : (reserveAt n true i.val:ℚ) ≤ (schedule q n d e r i.val:ℚ) :=
    by exact_mod_cast protectedBound small size d e r i
  exact ⟨lo.trans (le_max_left _ _),hi,w,max_le left
    ((mul_le_mul_of_nonneg_right fewer hi).trans pad),right⟩

#print axioms scheduledCover
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
