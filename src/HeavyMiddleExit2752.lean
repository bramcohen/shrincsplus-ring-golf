import Uniform2752LargeRetained

/-! RetainedContact2752 §9. Transport the split on the one changed
row. No spill term occurs in the retained estimate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort
open Finset Contacts Paths Batch
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem ExitChange.pointwise {old new : Row} {lo hi₁ hi₂ : ℚ} (g : ℤ)
    (br : ExitChange old new lo hi₁ hi₂)
    (gain : (g : ℚ) ≤ lo - (hi₁+hi₂))
    (k : Fin 3) (i : ℕ) (hi : i ∈ range 98) (hl : live k i) (hq : i+1 < 46) :
    new k (i+1) ≤ old k (i+1) - credit g k (i+1) := by
  unfold credit
  split
  · next e =>
      obtain ⟨v,x,y,z,t,ht,hx,l,u,w,hn⟩ := br.charges
      rw [e.1,e.2,ht,← Int.cast_sub]
      apply hn
      rw [Int.cast_sub]
      exact split_price hx l (add_le_add u w) gain
  · next e =>
      rw [sub_zero]
      exact br.other k i hi hl hq e

def middlePhysical : Row := fun k q =>
  W k q * ∑ j ∈ Ico 26 36, prob q (fun a r =>
    deepAt j k q a r ∧ MiddleBand.allowed (MiddleBand.physical k q) a r)

def MiddleChange (new : Row) :=
  ExitChange (fun k q => (middleOriginal k q : ℚ)) new
    (106434115835/10^6) (62654442015/10^6) (14320388608/10^6)

theorem middle_revised {new : Row} (h : MiddleChange new)
    (k : Fin 3) (i : ℕ) (hi : i ∈ range 98) (hl : live k i) (hq : i+1 < 46) :
    new k (i+1) ≤ midPrice k (i+1) := by
  have b := ExitChange.pointwise 29459 h (by norm_num) k i hi hl hq
  simpa only [midPrice,revised,Int.cast_ofNat] using b

theorem middle_of_change {new : Row} (br : MiddleChange new)
    (retained : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      middlePhysical k (i+1) ≤ new k (i+1)) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      W k (i+1) * (∑ j ∈ Ico 26 36, prob (i+1) (fun a r =>
        deepAt j k (i+1) a r ∧ MiddleBand.allowed (MiddleBand.physical k (i+1)) a r)) ≤
        midPrice k (i+1) :=
  fun k i hi hl hq => (retained k i hi hl hq).trans (middle_revised br k i hi hl hq)

#print axioms ExitChange.pointwise
#print axioms middle_revised
#print axioms middle_of_change
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort
