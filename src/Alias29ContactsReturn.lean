import Alias29ContactsRepair

namespace Short2755.Primary.RootGame.Alias29.Contacts
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
set_option maxRecDepth 5000
set_option maxHeartbeats 450000

variable {H : Type} (p : Tapes H) (w : Path)

def AliasSite (x y : Site) := Geometry.same x.val ((y.val:ℤ)+1024) ∨
    Geometry.same x.val ((y.val:ℤ)+1025)

theorem aliasNeeded {x y : Site} {b c : Bool} (ne : x≠y)
    (hit : step x b = step y c) : AliasSite x y := by
  have n : ¬ Geometry.same x.val y.val := by
    intro e
    have := x.isLt;have := y.isLt
    unfold Geometry.same at e
    exact ne (Fin.ext (by omega))
  exact aliasOnly (bitNat c) (bitNat b) n (eqChild _ _ _ _ hit)

theorem usedAlias {t : ℕ} {h : H} (a : Used p w t h) :
    AliasSite (p.pos h t) (w.site t) := by
  rcases a with ⟨ne,m|m|m⟩
  · rw [p.follows] at m;exact aliasNeeded ne m
  · rw [p.follows] at m;exact aliasNeeded ne m
  · exact aliasNeeded ne m

theorem aliasSeparated {x y : Site} (a : AliasSite x y) {z : ℤ}
    (e : Geometry.same z ((x.val:ℤ)-y.val)) (lo : -1024 < z) (hi : z < 1024) : False := by
  unfold AliasSite Geometry.same at *
  omega

def Release (t : ℕ) (h : H) (wide : Bool) :=
  let u : ℤ := if wide then 2 else 1
  Geometry.same (u*(1-2*(w.dir t).toNat))
    ((p.pos h (t+1)).val-(w.site (t+1)).val : ℤ)

theorem normalRelease {t : ℕ} {h : H} (a : p.pos h (t+1)=Sibling w t) :
    Release p w t h false := by
  unfold Release
  rw [a,Sibling,w.follows]
  cases w.dir t <;> simp [step,Geometry.same]

theorem sendRelease {t : ℕ} {h : H} (a : Extra p w t h) :
    Release p w t h true := by
  have e := (extraSend p w a).2
  unfold Release
  simpa only [if_true,mul_sub,mul_one,←mul_assoc,show (2:ℤ)*2=4 by decide] using e

theorem releaseSize {t : ℕ} {h : H} {b : Bool} (e : Release p w t h b) :
    ∃ z : ℤ, Geometry.same z ((p.pos h (t+1)).val-(w.site (t+1)).val : ℤ) ∧
    z ≠ 0 ∧ -2 ≤ z ∧ z ≤ 2 ∧ (b=false → -1 ≤ z ∧ z ≤ 1) := by
  unfold Release at e
  refine ⟨_,e,?_⟩
  cases b <;> cases w.dir t <;> decide

theorem ageOrdinary {t n : ℕ} {h : H} {b : Bool} (e : Release p w t h b)
    (a : Used p w (t+1+n) h) :
    9 ≤ n ∧ (b=false → 10 ≤ n) := by
  obtain ⟨z,s,_,lo,hi,sm⟩ := releaseSize p w e
  have g := physicalGap p w (t+1) n h s
  have k := usedAlias p w a
  constructor
  · by_contra! u
    obtain ⟨y,m,l,r,_⟩ := gapBound g lo hi
    have v := size_mono (show n ≤ 8 by omega)
    change _ ≤ 256 at v
    exact aliasSeparated k m (by omega) (by omega)
  · intro q
    by_contra! u
    obtain ⟨y,m,l,r,_⟩ := gapBound g (sm q).1 (sm q).2
    have v := size_mono (show n ≤ 9 by omega)
    change _ ≤ 512 at v
    exact aliasSeparated k m (by omega) (by omega)

theorem ageGuard {t n : ℕ} {h : H} {b : Bool} (e : Release p w t h b)
    (a : Support ((p.pos h (t+1+n)).val - (w.site (t+1+n)).val : ℤ)) :
    8 ≤ n ∧ (b=false → 9 ≤ n) := by
  obtain ⟨z,s,ne,lo,hi,sm⟩ := releaseSize p w e
  have g := physicalGap p w (t+1) n h s
  constructor
  · by_contra! u
    obtain ⟨y,m,l,r,i,j⟩ := gapBound g lo hi
    have v := size_mono (show n ≤ 7 by omega)
    change _ ≤ 128 at v
    have := supportSeparated a m (by omega) (by omega)
    omega
  · intro q
    by_contra! u
    obtain ⟨y,m,l,r,i,j⟩ := gapBound g (sm q).1 (sm q).2
    have v := size_mono (show n ≤ 8 by omega)
    change _ ≤ 256 at v
    have := supportSeparated a m (by omega) (by omega)
    omega

#print axioms ageOrdinary
#print axioms ageGuard
end Short2755.Primary.RootGame.Alias29.Contacts
