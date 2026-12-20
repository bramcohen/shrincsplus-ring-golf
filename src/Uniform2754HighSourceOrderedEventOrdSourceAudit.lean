import Uniform2754HighSourceOrderedEventOrdSourcePlane

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code

open _root_.Alias29.FastRows

namespace Plans
variable {charges : Nat} (plans : Plans charges)

def failures (a : Site) :=
  acc (fun g => if valid plans a g then 0 else 1) (a.age+10)

def slice (age G start n : Nat) :=
  acc (fun i => acc (fun r => failures plans ⟨age,1024+r,start+i,G⟩)
    (2^age+1)) n

theorem valid_at {age G start n : Nat} (h : slice plans age G start n = 0)
    {tc r g : Nat} (hl : start ≤ tc) (hr : tc < start+n) (hx : r ≤ 2^age)
    (hg : g < age+10) : valid plans ⟨age,1024+r,tc,G⟩ g = true := by
  unfold slice at h
  have h1 := acc_zero h (show tc-start < n by omega)
  rw [Nat.add_sub_of_le hl] at h1
  have h2 := acc_zero h1 (Nat.lt_succ_of_le hx)
  unfold failures at h2
  have h3 := acc_zero h2 hg
  split at h3
  · assumption
  contradiction

#print axioms valid_at
end Plans
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound.Packed.Markers.Source.Code
