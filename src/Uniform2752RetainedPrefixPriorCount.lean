import Uniform2752RetainedPrefixSorted

/-! Deducting earlier labels does not depend on the order chosen to
break ties. The product of the remaining choices is a falling factorial. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X : Type} [DecidableEq X] (stamp : X → ℕ) (R : Finset X)

def beforeSet (x : X) := R.filter fun y => stamp y < stamp x

theorem before_prod (g : ℕ → ℚ) (inj : Set.InjOn stamp ↑R) :
    (∏ x ∈ R, g (beforeSet stamp R x).card) = ∏ i ∈ range R.card, g i := by
  induction R using Finset.strongInductionOn with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with empty|hne
    · simp [empty]
    obtain ⟨x,hx,last⟩ := R.exists_max_image stamp hne
    have sub := erase_subset x R
    have atMax : beforeSet stamp R x = R.erase x := by
      ext y
      simp only [beforeSet,mem_filter,mem_erase]
      exact ⟨fun h => ⟨fun e => h.2.ne (congrArg stamp e),h.1⟩,
        fun h => ⟨h.2,(last y h.2).lt_of_ne (fun e => h.1 (inj h.2 hx e))⟩⟩
    have rest (z : X) (hz : z ∈ R.erase x) :
        beforeSet stamp R z = beforeSet stamp (R.erase x) z := by
      ext y
      simp only [beforeSet,mem_filter,mem_erase]
      exact ⟨fun h => ⟨⟨fun eq => by subst y; exact h.2.not_ge (last z (sub hz)),h.1⟩,h.2⟩,
        fun h => ⟨h.1.2,h.2⟩⟩
    have size : R.card = (R.erase x).card + 1 := (card_erase_add_one hx).symm
    rw [← prod_erase_mul _ _ hx,atMax,size,prod_range_succ]
    congr 1
    exact (prod_congr rfl fun z hz => congrArg (fun U : Finset X => g U.card) (rest z hz)).trans
      (ih _ (erase_ssubset hx) (inj.mono sub))

theorem before_fall (p c : ℕ) (inj : Set.InjOn stamp ↑R) :
    (∏ x ∈ R, ((p - c - (beforeSet stamp R x).card : ℕ) : ℚ)) =
      ((p-c).descFactorial R.card : ℚ) := by
  rw [before_prod stamp R (fun i => ((p-c-i : ℕ) : ℚ)) inj]
  generalize R.card = n
  induction n with
  | zero => simp
  | succ n ih => rw [prod_range_succ,ih,Nat.descFactorial_succ,Nat.cast_mul,mul_comm]

#print axioms before_fall
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
