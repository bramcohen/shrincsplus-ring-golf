import Uniform2754IncompleteSeedTransform
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
open Finset Contacts Terminal Reentry.Partial
open _root_.Uniform2754.IncompleteEndFold
open _root_.Alias29.FastEnd (layouts ways)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 12000

def bits (m : ℕ) : Masks.Mask := fun i => m.testBit i.val

def selects (m : ℕ) (v : Masks.Mask) := ∀ i, v i = true → (bits m) i = true

def joined (m n : ℕ) := pairMask8.symm (bits m,bits n)

theorem bit_count (m : ℕ) (hm : m < 16) : degree4 (bits m) = (failedSlots m).length := by
  have h : ∀ j < 16, degree4 (bits j) = (failedSlots j).length := by decide +kernel
  exact h m hm

theorem joined_count (m n : ℕ) (hm : m < 16) (hn : n < 16) :
    (joined m n).card = (failedSlots m).length + (failedSlots n).length := by
  have e : (left8 (joined m n),right8 (joined m n)) = (bits m,bits n) :=
    pairMask8.apply_symm_apply _
  rw [card8,(Prod.mk.inj e).1,(Prod.mk.inj e).2,bit_count m hm,bit_count n hn]

theorem joined_sub (m n : ℕ) (A : Finset (Fin 8)) :
    A ⊆ joined m n ↔ selects m (left8 A) ∧ selects n (right8 A) := by
  have e (i : Fin 4 ⊕ Fin 4) :
      coord8 i ∈ joined m n ↔ Sum.elim (bits m) (bits n) i = true := by
    change coord8 i ∈ univ.filter (fun j => Sum.elim (bits m) (bits n) (coord8.symm j)) ↔ _
    simp
  constructor
  · intro h
    exact ⟨fun i hi => (e (.inl i)).mp (h (of_decide_eq_true hi)),
      fun i hi => (e (.inr i)).mp (h (of_decide_eq_true hi))⟩
  rintro ⟨a,b⟩ j hj
  obtain ⟨i,rfl⟩ := coord8.surjective j
  apply (e i).mpr
  cases i with
  | inl i => exact a i (decide_eq_true hj)
  | inr i => exact b i (decide_eq_true hj)

#print axioms joined_sub
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.EarlyCut.Seed
