import Uniform2754OrdinaryHistoryMarks
import Uniform2754OrdinaryHistoryArrivalProduct
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
section
variable {H X : Type} {p : X → Path} {u b : ℕ} {key : X → Fin u}
    {w : Path} {Z : Finset X} {M : ℚ} {g : H → Status} {j : H}

def pairTag (g : H → Status) (a : ℕ) (j : H) : ℚ :=
  (if tagged g a 2 j then 2 else 1)*(if tagged g a 4 j then 4 else 1)

def bump (g : H → Status) (b : ℕ) (j : H) :=
  pairTag g (b-2) j * pairTag g (b-3) j

theorem tagLower (a : ℕ) : 1 ≤ pairTag g a j := by
  unfold pairTag
  split_ifs <;> norm_num

theorem bumpLower : 1 ≤ bump g b j :=
  one_le_mul_of_one_le_of_one_le (tagLower _) (tagLower _)

theorem tagUpper [Fintype H] (un : unique g) (a : ℕ) : ∏ j,pairTag g a j ≤ 8 := by
  unfold pairTag
  rw [prod_mul_distrib,prodSingle _ _ (un a 2 (by simp)),prodSingle _ _ (un a 4 (by simp))]
  split_ifs <;> norm_num

theorem bumpUpper [Fintype H] (un : unique g) (b : ℕ) : ∏ j,bump g b j ≤ 64 := by
  unfold bump
  rw [prod_mul_distrib]
  exact (mul_le_mul (tagUpper un _) (tagUpper un _)
    (prod_nonneg fun _ _ => zero_le_one.trans (tagLower _)) (by norm_num)).trans (by norm_num)

theorem tagCover {a i r : ℕ} {m : Bool} (e : g j=.released a i r m)
    (hr : r=1 ∨ r=2 ∨ r=4) : (premium r m : ℚ) ≤ pairTag g a j := by
  cases m
  · simpa [premium] using (tagLower (g:=g) (j:=j) a)
  rcases hr with rfl|rfl|rfl
  · simpa [premium] using (tagLower (g:=g) (j:=j) a)
  · rw [pairTag,if_pos (show tagged g a 2 j from ⟨i,e⟩)]
    split <;> norm_num [premium]
  rw [pairTag,if_pos (show tagged g a 4 j from ⟨i,e⟩)]
  split <;> norm_num [premium]

theorem slotCheap (hu : Width u) (old : History p key w Z b M (g j))
    (off : (g j).live=false) (i : ℕ) :
    (g j).rate u b i ≤ (2:ℚ)/4096 * bump g b j := by
  have one : 1 ≤ bump g b j := bumpLower
  cases e : g j with
  | centered => simp [e,Status.live] at off
  | pending => exact (startSmall hu b).trans (le_mul_of_one_le_right (by norm_num) one)
  | released a d r m =>
    rw [e] at old
    have hc := tagCover e old.2.2.2.2.1.1
    have two : b-a=2 → (premium r m:ℚ) ≤ bump g b j := by
      intro h
      rw [bump,show b-2=a by omega]
      exact hc.trans (le_mul_of_one_le_right (zero_le_one.trans (tagLower _)) (tagLower _))
    have three : b-a=3 → (premium r m:ℚ) ≤ bump g b j := by
      intro h
      rw [bump,show b-3=a by omega]
      exact hc.trans (le_mul_of_one_le_left (zero_le_one.trans (tagLower _)) (tagLower _))
    rw [Status.rate,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    unfold enter
    split_ifs <;> push_cast <;> solve | linarith | linarith [two (by assumption)] | linarith [three (by assumption)]

#print axioms slotCheap
#print axioms bumpUpper
end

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
