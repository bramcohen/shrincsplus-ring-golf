import Uniform2754ChainRadiusProofJointShiftTags
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000




theorem noLastPremium {H : Type} [Fintype H] (r : H → Choice)
    (e : stays r = Fintype.card H) (j : H) :
    (r j).radius ≠ 2 ∧ (r j).radius ≠ 4 := by
  unfold stays at e
  have a := eq_univ_of_card _ e
  have hj : j ∈ univ.filter (fun k => (r k).shape ≠ .dark ∧ ((r k).shape.atSlot 3).live=true) :=
    by rw [a]; exact mem_univ j
  have l := (mem_filter.mp hj).2.2
  have h (p : (r j).radius=2 ∨ (r j).radius=4) := (mustExit _ p).2
  exact ⟨fun x => Bool.false_ne_true ((h (.inl x)).symm.trans l),
    fun x => Bool.false_ne_true ((h (.inr x)).symm.trans l)⟩

theorem lastPremium (u b k : ℕ) (n : Bool → ℕ) (m d : Mask) (v : Bool) :
    unitCoeff u b k n m v d (populationSize k n) =
    if m.Nonempty then 0 else unitCoeff u b k n m false d (populationSize k n) := by
  simp only [recoverWhole _ _ _ _ _ _ _ _ (Nat.lt_succ_self _),_root_.Alias29.Radix.atDegree]
  have fixed (s : FullEvidence u b k n m) (hs : indexOf u b k n m s = populationSize k n) :
      ¬m.Nonempty ∧ whole u b k n m v d s = whole u b k n m false d s := by
    have y : stays (picked s.2.2.1) = Fintype.card (Factory k n) := hs.trans (counts k n).1.symm
    constructor
    · intro h
      obtain ⟨j,hj⟩ := (actualFour s.2.2.1).mpr h
      exact (noLastPremium _ y j).2 hj
    unfold whole units
    split
    · refine prod_congr rfl fun j _ => ?_
      simp [rawNum,(noLastPremium _ y j).1]
    rfl
  split
  · next h => exact sum_eq_zero fun s hs => ((fixed s (mem_filter.mp hs).2).1 h).elim
  exact sum_congr rfl fun s hs => (fixed s (mem_filter.mp hs).2).2

theorem noLastMode (u b k : ℕ) (n : Bool → ℕ) (i j h : Bool) (t : Fin 4) (ht : t.val ≠ 0) :
    modeWord u b k n i j (populationSize k n) h t = 0 := by
  unfold modeWord
  refine sum_eq_zero fun d _ => ?_
  split
  · dsimp only
    rw [lastPremium _ _ _ _ _ _ true,lastPremium _ _ _ _ _ _ false]
    by_cases e : (needMask i d).Nonempty <;> simp [portion,e,Ne.symm ht]
  rfl
#print axioms noLastMode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
