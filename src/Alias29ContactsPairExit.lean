import Alias29ContactsDemand
import Alias29ContactsPairRun
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 600000
set_option maxRecDepth 6500

variable {a w : Path} {s t n : ℕ}

theorem leftSize {e : Event} (h : event a w t=e) (r : e.out=true) :
    Released a w (t+1) (if e.extra then 2 else 1) := by
  subst e
  obtain ⟨z,k,u,l,j,m⟩ := releaseSize _ _ (leave a w t r)
  refine ⟨z,k,u,?_⟩
  split
  · exact ⟨l,j⟩
  · rename_i n
    exact m (Bool.eq_false_iff.mpr n)

theorem quietSize {o d : Bool} (h : a.site t = pairSite (w.site t) d o)
    (dark : event a w t=.silent) :
    Released a w (t+1) (if o then 4 else 1) := by
  have z := gapStep (unitTape a) w (t:=t) (h:=())
    (z:=if o then (if d then 1023 else 1026) else (if d then 1024 else 1025))
    (by change Geometry.same _ ((a.site t).val-(w.site t).val : ℤ)
        rw [h]
        cases o <;> cases d <;> simp [Geometry.same,pairSite] <;> omega)
  simp only [unitTape] at z
  refine ⟨(if d then -1 else 1)*(if o then 3 else 1)+(a.dir t).toNat-(w.dir t).toNat,?_,?_⟩
  · unfold Geometry.same at z ⊢
    cases o <;> cases d <;> simp at z ⊢ <;> omega
  cases o
  · rw [event,h,innerChoice] at dark
    cases b : a.dir t <;> cases c : w.dir t <;> cases d <;> simp [innerEvent,b,c] at dark ⊢
  · cases a.dir t <;> cases w.dir t <;> cases d <;> decide

theorem ageOuterGuard {bound : ℕ} (r : Released a w s bound)
    (h : Support ((a.site (s+n)).val-(w.site (s+n)).val : ℤ)) :
    (bound ≤ 4 → 7 ≤ n) ∧ (bound ≤ 2 → 8 ≤ n) ∧ (bound ≤ 1 → 9 ≤ n) := by
  obtain ⟨d,k,u,lo,hi⟩ := r
  have z := physicalGap (unitTape a) w s n () k
  refine ⟨?_,?_,?_⟩
  all_goals
    intro q
    by_contra! l
  · obtain ⟨y,f,g,j,_,_⟩ := gapBound (m:=4) z (by omega) (by omega)
    have v := size_mono (show n ≤ 6 by omega)
    change _ ≤ 64 at v
    have := supportSeparated h f (by omega) (by omega)
    omega
  · obtain ⟨y,f,g,j,_,_⟩ := gapBound (m:=2) z (by omega) (by omega)
    have v := size_mono (show n ≤ 7 by omega)
    change _ ≤ 128 at v
    have := supportSeparated h f (by omega) (by omega)
    omega
  · obtain ⟨y,f,g,j,_,_⟩ := gapBound (m:=1) z (by omega) (by omega)
    have v := size_mono (show n ≤ 8 by omega)
    change _ ≤ 256 at v
    have := supportSeparated h f (by omega) (by omega)
    omega

#print axioms leftSize
#print axioms quietSize
#print axioms ageOuterGuard
end Short2755.Primary.RootGame.Alias29.Reentry
-- probe orig032 1231
