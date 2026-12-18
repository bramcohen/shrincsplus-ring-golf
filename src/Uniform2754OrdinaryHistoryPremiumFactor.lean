import Uniform2754OrdinaryHistoryPremium
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {u b : ℕ} {key : X → Fin u}
    {w : Path} {Z : H → Finset X} {M : H → ℚ} {g : H → Status} {z : ℚ} {m : Mask}

omit [DecidableEq H] [Fintype H] in
theorem freeCheap {j : H} (hu : Width u) (old : History p key w (Z j) b (M j) (g j)) (hz : 0 ≤ z)
    (off : (g j).live=false) (f : Fin 4 → Bool) :
    factor u b z none (g j) f ≤ (1+z/128)*bump g b j := by
  rw [asList,offers,menu,off,if_neg Bool.false_ne_true]
  let L := active (starts u b)
  have no : Run.dark ∉ L := (menuSlots ⟨starts u b,by unfold starts;split_ifs <;> omega⟩).2
  change (((Run.dark :: L).map Choice.plain).map (single u b z none (g j))).sum ≤ _
  rw [List.map_map,List.map_cons,List.sum_cons]
  have head : (single u b z none (g j) ∘ Choice.plain) .dark = 1 := by
    simp [single,extra,cost,Choice.shape]
  rw [head]
  have e : (L.map (single u b z none (g j) ∘ Choice.plain)).sum =
      mass (g j) u b (fun _ => false) * z := by
    unfold mass
    rw [sumMul,List.map_map]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r hr
    have ne : r ≠ .dark := fun h => no (h ▸ hr)
    simp [single,extra,Choice.shape,off,ne]
  rw [e]
  have t := mul_le_mul_of_nonneg_right (massBound (slotCheap hu old off) (fun _ => false)) hz
  linarith [show 1 ≤ bump g b j from bumpLower]

omit [DecidableEq H] in
theorem factorCheap (un : unique g) (hu : Width u) (old : ∀ j,History p key w (Z j) b (M j) (g j))
    (hz : 0 ≤ z) (a : Labeling m H) (f : Fin 4 → Bool) :
    (∏ j,factor u b z (role a j) (g j) f) ≤
      ((1+z/128)^Fintype.card H * 64) * (1/64:ℚ)^(m.card*2) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (bumpUpper un b) (by positivity)) (by positivity))
  rw [←roleNumber a,←prod_const,prod_filter,←card_univ,←prod_const,←prod_mul_distrib,←prod_mul_distrib]
  apply prod_le_prod (fun _ _ => factorPos hz ..)
  intro j _
  have lo : 1 ≤ bump g b j := bumpLower
  cases he : role a j with
  | none =>
    rw [if_neg (by simp),mul_one]
    cases h : (g j).live with
    | false => exact freeCheap (g:=g) (j:=j) hu (old j) hz h f
    | true =>
      have e : g j=.centered := by cases t : g j <;> simp [t,Status.live] at h ⊢
      rw [e,center]
      exact one_le_mul_of_one_le_of_one_le (by linarith) lo
  | some l =>
    rw [if_pos (by simp)]
    exact (reserved hu (old j) l f).trans (le_mul_of_one_le_left (by norm_num)
      (one_le_mul_of_one_le_of_one_le (by linarith) lo))

#print axioms factorCheap

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
