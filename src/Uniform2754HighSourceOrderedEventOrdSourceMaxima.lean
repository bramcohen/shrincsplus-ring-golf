import Uniform2754HighSourceOrderedEventOrdWindowData

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
variable (f : ℕ → ℕ)

def maximum : ℕ → ℕ → ℕ
  | 0, i => f (i%2049)
  | h+1, i => max (maximum h i) (maximum h ((i+2^h)%2049))

theorem maximum_bound (h i j : ℕ) (hj : j < 2^h) :
    f ((i+j)%2049) ≤ maximum f h i := by
  induction h generalizing i j with
  | zero =>
    rw [pow_zero] at hj
    simp [maximum,show j = 0 by omega]
  | succ h ih =>
    rw [maximum]
    by_cases he : j < 2^h
    · exact le_max_of_le_left (ih i j he)
    rw [pow_succ] at hj
    apply le_max_of_le_right
    have e : ((i+2^h)%2049+(j-2^h))%2049 = (i+j)%2049 := by
      rw [Nat.mod_add_mod,add_assoc,Nat.add_sub_of_le (le_of_not_gt he)]
    rw [←e]
    exact ih _ _ (by omega)

theorem maximum_attained (h i : ℕ) :
    ∃ j < 2^h, maximum f h i = f ((i+j)%2049) := by
  induction h generalizing i with
  | zero => exact ⟨0,by decide,rfl⟩
  | succ h ih =>
    obtain ⟨j,hj,he⟩ := ih i
    obtain ⟨t,ht,hf⟩ := ih ((i+2^h)%2049)
    rw [maximum,pow_succ,he,hf,Nat.mod_add_mod,add_assoc]
    rcases le_total (f ((i+j)%2049)) (f ((i+(2^h+t))%2049)) with h1|h1
    · exact ⟨2^h+t,by omega,max_eq_right h1⟩
    exact ⟨j,by omega,max_eq_left h1⟩

#print axioms maximum_bound
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
