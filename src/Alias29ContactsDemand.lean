import Alias29ContactsPairSite
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Contacts _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxHeartbeats 650000
set_option maxRecDepth 6000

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
end Short2755.Primary.RootGame.Alias29.Reentry
-- probe orig032 1231
