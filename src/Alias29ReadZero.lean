import Alias29ReadBlock
namespace Short2755.Primary.RootGame.Alias29.Paths
open _root_.Alias29 _root_.Alias29.Transform _root_.Alias29.Radix Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000
def absent (e : Atom) := e.visit ≠ 0 ∧ ¬select e 0
instance (e : Atom) : Decidable (absent e) := by unfold absent; infer_instance
theorem firstEmpty :
    (∀ s < 5, ∀ e ∈ cohort s 2 true, absent e) ∧
    (∀ s < 5, s ≠ 0 → ∀ e ∈ cohort s 2 false, absent e) := by decide +kernel

variable {H : Type} [Fintype H] [DecidableEq H] (b : ℕ) (l : H → List Atom)
theorem noFirst (h : ∀ j, ∀ e ∈ l j, absent e) (x : Assignment b l) :
    population b l x = 0 := by
  have m : Dep.maximum (signal b l) x 0 ≤ 0 := by
    rw [Dep.maximum,Finset.sup_le_iff]
    intro j _
    have a := h j _ (List.get_mem _ (x j).1)
    simp only [signal,offerAt,Fin.val_zero,a.1,a.2,if_false,max_self,le_refl]
  rw [population,Contacts.admitted,card_eq_zero]
  apply eq_empty_of_forall_notMem
  intro z hz
  exact Nat.not_lt_zero _ (lt_of_lt_of_le ((mem_filter.mp hz).2 0) m)

theorem clearZero (s a c : ℕ) (hs : s ≤ 4) (ha : s ≠ 0 ∨ a=0) :
    readMark b s 4 0 a c = 0 := by
  let e := Equiv.refl (Groups 0 a c)
  let f := fun j => profiles s 2 0 a c (e j)
  have h : ∀ j, ∀ q ∈ f j, absent q := by
    intro j
    rcases j with j|j|j
    · exact Fin.elim0 j
    · have hp : 0 < a := Nat.zero_lt_of_lt j.isLt
      exact firstEmpty.2 s (by omega) (by omega)
    · exact firstEmpty.1 s (by omega)
  rw [markCorrect _ _ _ _ _ _ hs (by constructor <;> decide),
    markLink _ _ _ _ _ _ e hs (by constructor <;> decide)]
  change ((pack _ (weight b f 4) (continuing b f)) : ℤ) = _
  simp [pack,weight,noFirst b f h]

theorem noSurvivor : ∀ d < 4, ∀ e ∈ aligned 0, markAllowed d e = true → e.stay = 0 := by
  decide +kernel
theorem clearInternal (s d k : ℕ) (hs : s ≤ 4) (hd : d ∈ Set.Icc 1 3)
    (hk : k ≤ 6) (i : ℕ) (hi : 0 < i) (hi' : i ≤ 6) :
    unpack base (readMark b s d k 0 0).toNat i = 0 := by
  let e := Equiv.refl (Groups k 0 0)
  let f := fun j => profiles s 2 k 0 0 (e j)
  have hd' : d ∈ Set.Icc 1 4 := ⟨hd.1,hd.2.trans (by decide)⟩
  rw [markCorrect _ _ _ _ _ _ hs hd',markDecoded b s d k 0 0 e hs hd' (by omega) _ hi',atDegree]
  apply sum_eq_zero
  intro x hx
  have hx' : continuing b f x = i := (mem_filter.mp hx).2
  change weight b f d x = 0
  rw [weight]
  split
  · rename_i h
    have hzero : continuing b f x = 0 := by
      apply sum_eq_zero
      intro j _
      have ha := h j
      rcases j with j|j|j
      · exact noSurvivor d (Nat.lt_succ_of_le hd.2) _ (List.get_mem _ _) ha
      · exact Fin.elim0 j
      · exact Fin.elim0 j
    omega
  · rfl
#print axioms clearZero
#print axioms clearInternal
end
end Short2755.Primary.RootGame.Alias29.Paths
