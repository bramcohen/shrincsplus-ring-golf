import Alias29Digits
import Alias29BinMass
namespace Short2755.Primary.RootGame.Alias29.Contacts
open Finset _root_.Alias29.Transform
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
variable {H A R : Type} [Fintype H] [DecidableEq H] [Fintype A] [Fintype R]
variable (d : H → A → Draw) (w : Path) (start : ℕ) (cap : Fin 4 → ℕ) (v : R → ℕ → ℕ)
  (wt : H → A → ℚ)

def passCount (s : H → A) := (univ.filter (fun a => pass d w start s (v a))).card
def massAt (i : ℕ) :=
    ∑ b ∈ box (fun j => cap j+1),
      coeff (fun j => cap j+1) (fun m => (bin (Fintype.card R) (admitted start v m) i:ℚ)/
        (Fintype.card R*2048)) b * ∏ j, row (offer d w start cap) wt b j

variable (hd : ∀ j z (i : Fin 4), (d j z).digit (start+i.val) ≤ cap i)
    (hv : ∀ a (i : Fin 4), v a (start+i.val) ≤ cap i)
include hd hv
theorem massEq (i : ℕ) :
    massAt d w start cap v wt i =
      ∑ s : H → A, (bin (Fintype.card R) (passCount d w start v s) i:ℚ) /
        (Fintype.card R*2048) * ∏ j, wt j (s j) :=
  (coverageTransform d w start cap v wt
    (fun f => (bin (Fintype.card R) f i:ℚ)/(Fintype.card R*2048)) hd hv).symm

theorem digitBill (hr : 0 < Fintype.card R) (limit : Fintype.card R ≤ 2048)
    (hw : ∀ j z, 0 ≤ wt j z) (m e y : ℚ) (hm : 0 ≤ m) (he : 0 ≤ e) (hy : 0 ≤ y) :
    (∑ s : H → A, quote m e (y*((passCount d w start v s:ℚ)/Fintype.card R)) *
      ∏ j, wt j (s j)) ≤
      ∑ i ∈ range 12, massAt d w start cap v wt i * quote m (1/2^i*e) y := by
  simp_rw [massEq d w start cap v wt hd hv, sum_mul]
  rw [sum_comm (s:=range 12)]
  apply sum_le_sum
  intro s _
  have u : passCount d w start v s ≤ Fintype.card R := card_le_univ _
  refine (mul_le_mul_of_nonneg_right (binQuote _ _ hr limit u m e y hm he hy)
    (prod_nonneg fun j _ => hw j (s j))).trans_eq ?_
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by ring

#print axioms digitBill
end
end Short2755.Primary.RootGame.Alias29.Contacts
