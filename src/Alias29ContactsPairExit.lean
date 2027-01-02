import Alias29ContactsPairSite
import Alias29ContactsPairRun
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 650000
set_option maxRecDepth 6500
section
def Demand (a w : Path) (t : ℕ) : Prop :=
  Used (unitTape a) w t () ∨
  ∃ k o, t = k+1 ∧ a.site t = pairSite (w.site t) (w.dir k) o

variable {a w : Path} {s t n : ℕ}

theorem demandFar (e : Demand a w t) : Far (unitTape a) w t () := by
  rcases e with h|⟨_,_,_,h⟩
  · exact usedFar _ _ h
  · exact siteFar h

/-- Last direction precludes the two outer positions at absolute distance 1023
when the previous gap has absolute value at most 511. -/
theorem noDemand (e : Close (unitTape a) w t () 511) : ¬ Demand a w (t+1) := by
  rintro (h|⟨k,o,q,h⟩)
  · obtain ⟨z,l,u,v⟩ := closeStep _ _ e
    exact aliasSeparated (usedAlias _ _ h) v (by omega) (by omega)
  have m : k=t := by omega
  subst k
  obtain ⟨z,l,u,v⟩ := e
  have d := gapStep _ _ v
  change Geometry.same (2*z+(a.dir t).toNat-(w.dir t).toNat)
      ((a.site (t+1)).val - (w.site (t+1)).val : ℤ) at d
  rw [h] at d
  have u' := bitNat (a.dir t)
  unfold bit at u'
  let x : ℤ := 2*z+(a.dir t).toNat-(w.dir t).toNat
  have v' := bitNat (w.dir t)
  unfold bit at v'
  have m : -1023 ≤ x ∧ x ≤ 1023 := by unfold x;omega
  have n : x%2049 = if 0≤x then x else x+2049 := by
    split
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · rw [show x%2049 = (x+2049)%2049 by omega,Int.emod_eq_of_lt (by omega) (by omega)]
  unfold Geometry.same at d
  rw [n] at d
  unfold x at d
  cases o <;> cases k : w.dir t <;> simp [pairSite,k] at d <;> split_ifs at d <;> omega

theorem demandReachable {u : ℕ} (ha : (a.site 0).val < u)
    (hw : (w.site 0).val < u) (e : Demand a w t) : 1024 < u*2^t := by
  by_contra! m
  cases t with
  | zero =>
    rcases e with h|⟨k,_,m,_⟩
    · exact False.elim ((not_lt.mpr m) (reachable _ _ (h:=()) ha hw h))
    · omega
  | succ t =>
    rw [pow_succ,←mul_assoc] at m
    have x := pathWidth a ha t
    have y := pathWidth w hw t
    exact noDemand ⟨((a.site t).val - (w.site t).val : ℤ),by omega,by omega,rfl⟩ e

/-- Allow a silent inner to leave in either direction and an outer at any
nonzero distance up to four. -/
def Released (a w : Path) (s bound : ℕ) : Prop :=
  ∃ d : ℤ, Geometry.same d ((a.site s).val-(w.site s).val : ℤ) ∧ d≠0 ∧
    -(bound:ℤ) ≤ d ∧ d ≤ bound

theorem ageDemand {bound : ℕ} (r : Released a w s bound)
    (h : Demand a w (s+n)) :
    (8 ≤ n ∨ 4 < bound) := by
  by_contra! l
  obtain ⟨d,k,dne,lo,hi⟩ := r
  have z := physicalGap (unitTape a) w s n () k
  obtain ⟨y,f,g,j,_⟩ := gapBound (m:=4) z (by omega) (by omega)
  have u := size_mono (show n ≤ 7 by omega)
  change _ ≤ 128 at u
  exact closeNotFar _ _ ⟨y,by omega,by omega,f⟩ (show (1022:ℤ) ≤ 1022 by decide) (demandFar h)

theorem ageNarrow {bound : ℕ} (r : Released a w s bound) (hb : bound ≤ 2)
    (h : Demand a w (s+n)) :
    9 ≤ n ∧ (bound ≤ 1 → 10 ≤ n) := by
  obtain ⟨d,k,dne,lo,hi⟩ := r
  constructor
  · by_contra! l
    have z := physicalGap (unitTape a) w s n () k
    obtain ⟨y,f,g,j,_⟩ := gapBound (m:=2) z (by omega) (by omega)
    have u := size_mono (show n ≤ 8 by omega)
    change _ ≤ 256 at u
    exact closeNotFar _ _ ⟨y,by omega,by omega,f⟩ (show (1022:ℤ) ≤ 1022 by decide) (demandFar h)
  intro q
  by_contra! l
  have v := ageDemand (a:=a) (w:=w) (s:=s) (bound:=bound) ⟨d,k,dne,lo,hi⟩ h
  have z := physicalGap (unitTape a) w s (n-1) () k
  obtain ⟨y,f,g,j,_⟩ := gapBound (m:=1) z (by omega) (by omega)
  have u := size_mono (show n-1 ≤ 8 by omega)
  change _ ≤ 256 at u
  rw [show s+n=s+(n-1)+1 by omega] at h
  exact noDemand ⟨y,by omega,by omega,f⟩ h

#print axioms ageNarrow
#print axioms noDemand
#print axioms demandReachable
#print axioms ageDemand
end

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
