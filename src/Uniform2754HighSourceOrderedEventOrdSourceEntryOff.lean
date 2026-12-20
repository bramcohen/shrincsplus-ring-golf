import Uniform2754HighSourceOrderedEventOrdSourceBeforePin

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source

theorem ten_off (u : Fin 3) (r s : Ticket) (t x : ℕ) (hx : x ≤ 64)
    (h : occupied u r (t+3) (6,x) s) : ¬onS u r s t := by
  intro ho
  unfold onS at ho
  have hr := position (Event.path u r) t 3
  have hs := position (Event.path u s) t 10
  rw [ho] at hs
  have ha := small 3 (read (Event.path u r) t 3)
  have hb := small 10 (read (Event.path u s) t 10)
  change (firstFrame u r (t+3)).atSite 6 ((Event.path u s).site (t+10)) (1024+x) at h
  let i : ℤ := encode 3 (read (Event.path u r) t 3)
  let l : ℤ := encode 10 (read (Event.path u s) t 10)
  let y : ℤ := ((Event.path u s).site (t+10)).val
  let v : ℤ := ((Event.path u r).site t).val
  let w : ℤ := ((Event.path u r).site (t+3)).val
  have hw : w = (v*8+i)%2049 := by unfold w v i; norm_num at hr; omega
  have hy : y = (v*1024+l)%2049 := by unfold y v l; norm_num at hs; omega
  have hh (b : ℤ) : ∃ m : ℤ, y - 64*((2*w+b)%2049) =
      (l-128*i-64*b)+2049*m := by
    refine ⟨128*((v*8+i)/2049)+64*((2*w+b)/2049)-(v*1024+l)/2049,?_⟩
    omega
  have hi : 0 ≤ i ∧ i < 8 := by unfold i; norm_num at ha; omega
  have hl : 0 ≤ l ∧ l < 1024 := by unfold l; norm_num at hb; omega
  cases hc : (Event.path u r).dir (t+3) <;>
    norm_num [firstFrame,FrameOf.atSite,Geometry.orient,Geometry.same,Geometry.size,
      Sibling,step,hc] at h
  · obtain ⟨q,hq⟩ := hh 1
    change (64*((2*w+1)%2049)-y+63)%2049 = (1024+(x:ℤ))%2049 at h
    rw [show 64*((2*w+1)%2049)-y+63 = (127+128*i-l)+2049*(-q) by omega,
      Int.add_mul_emod_self_left] at h
    obtain ⟨m,hm⟩ := Int.modEq_iff_dvd.mp h
    by_cases hm' : m ≤ 0 <;> omega
  obtain ⟨q,hq⟩ := hh 0
  simp only [add_zero,mul_zero,sub_zero] at hq
  change (y-64*((2*w)%2049))%2049 = (1024+(x:ℤ))%2049 at h
  rw [hq,Int.add_mul_emod_self_left] at h
  obtain ⟨m,hm⟩ := Int.modEq_iff_dvd.mp h
  by_cases hm' : m ≤ 0 <;> omega

theorem entry_off (u : Fin 3) (r s : Ticket) (j age x t : ℕ)
    (ha : age ≤ 6) (hx : x ≤ 64) (ht : t ≤ j) (hj : j ≤ t+3)
    (h : occupied u r j (age,x) s) : ¬onS u r s t := by
  by_cases hu : j+1+age ≤ t+9
  · exact before_off u r j age x ha hx s h (by omega) hu
  have eq : j = t+3 := by omega
  have he : age = 6 := by omega
  subst j age
  exact ten_off u r s t x hx h

#print axioms entry_off
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
