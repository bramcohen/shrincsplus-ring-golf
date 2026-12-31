import Uniform2752ProductSparse

namespace Uniform2754.ChainDetailed.Product.Generated
open Short2755.Primary.RootGame Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2752ProductScalarFold (stack)
open Uniform2752ProductBanks (low)
set_option autoImplicit false
set_option maxHeartbeats 3000000
noncomputable section

def first (q u : Nat) := page (roundOffers (O q u)) (G q)
def readL (q u : Nat) (V : Page) :=
  LRootGe9 u q V (stack low q u 11 0)
def M (q u : Nat) (V : Page) :=
  ∑ j : Fin q, wRoot u q j * readL q u V j 0
def F (q : Nat) (k : Fin 3) (V : Page) :=
  ∑ j : Fin q, wRoot (Event.width k) q j *
    Reentry.Phi (aOf k) (bOf k) (readL q (Event.width k) V j) 0

theorem readout (k : Fin 3) (i : Fin 28)
    (hk : k.val = 0 ∨ k.val = 1) (lo : 2 ≤ i.val+1) (V : Page)
    (h : ∀ j : Fin (i.val+1), j.val < 8 → ∀ r : Nat, r = 0 ∨ r = 16 ∨ r = 17 →
      first (i.val+1) (Event.width k) 0 (rsRoot j) r ≤ V 0 (rsRoot j) r) :
    let A := cell k i hk lo
    let m := M (i.val+1) (Event.width k) V
    let f := F (i.val+1) k V
    A.meanRoot ≤ m ∧ A.feeRoot ≤ f ∧ A.diagRoot ≤ min (m/2) f := by
  let q := i.val+1
  let u := Event.width k
  let X := first q u
  have le : ∀ j : Fin q, ∀ r : Nat, r = 0 ∨ r = 16 ∨ r = 17 →
      readL q u X j r ≤ readL q u V j r := by
    intro j r hr
    unfold readL LRootGe9
    split
    · rename_i hj
      exact mul_le_mul_of_nonneg_left (h j hj r hr) (hscRoot u q j)
    · exact le_rfl
  have m : (cell k i hk lo).meanRoot ≤ M q u V := by
    change M q u X ≤ M q u V
    unfold M
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (le j 0 (Or.inl rfl)) (hw0Root u q j)
  have f : (cell k i hk lo).feeRoot ≤ F q k V := by
    change F q k X ≤ F q k V
    unfold F
    refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hw0Root u q j)
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le j 16 (Or.inr (Or.inl rfl))) (haOf k))
      (mul_le_mul_of_nonneg_left (le j 17 (Or.inr (Or.inr rfl))) (hbOf k))
  exact ⟨m,f,(diagonal _).trans
    (min_le_min (div_le_div_of_nonneg_right m (by norm_num)) f)⟩

#print axioms readout
end
end Uniform2754.ChainDetailed.Product.Generated
