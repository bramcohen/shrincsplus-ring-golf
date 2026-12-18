import Alias29PathWord
import Alias29CDF
namespace Short2755.Primary.RootGame.Alias29.Paths
open Contacts Finset _root_.Alias29.CDF
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
def vec (b : ℕ) (z : Fin (radix b)) : Quad := fun i => digitAt b z (4*b+i.val)
def countAt (packed : ℕ) (m : Quad) :=
  if m 0 = 0 ∨ m 1 = 0 ∨ m 2 = 0 ∨ m 3 = 0 then 0
  else packed / R^idx (fun i => m i-1) % R
theorem counted (b : ℕ) (m : Quad) (hm : ∀ i, m i ≤ cap b + 1) :
    countAt (table (vec b)*kernel) m = admitted (4*b) (digitAt b) m := by
  have small : cap b ≤ 8 := by unfold cap; split_ifs <;> decide
  have hv (z : Fin (radix b)) (i : Fin 4) : vec b z i ≤ 8 :=
    (bounded b z _).trans small
  have ha : Fintype.card (Fin (radix b)) ≤ 2048 := by rw [Fintype.card_fin]; exact (limits b).2
  unfold countAt admitted
  split
  · rename_i h
    have bad : ∃ i, m i = 0 := by
      rcases h with h|h|h|h
      · exact ⟨0,h⟩
      · exact ⟨1,h⟩
      · exact ⟨2,h⟩
      · exact ⟨3,h⟩
    obtain ⟨i,hi⟩ := bad
    symm
    apply card_eq_zero.mpr
    ext z
    simp only [mem_filter,notMem_empty,iff_false]
    intro h
    exact Nat.not_lt_zero _ (hi ▸ h.2 i)
  · rename_i h
    have hp (i : Fin 4) : m i ≠ 0 := by fin_cases i <;> simp_all
    rw [prefixCount (vec b) hv ha _ (fun i => by have := hm i; change m i - 1 ≤ 8; omega)]
    congr 1
    apply filter_congr
    intro z _
    change (∀ i, digitAt b z (4*b+i.val) ≤ m i - 1) ↔ _
    apply forall_congr'
    intro i
    have := hp i
    omega
#print axioms counted
end
end Short2755.Primary.RootGame.Alias29.Paths
