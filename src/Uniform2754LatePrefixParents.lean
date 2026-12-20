import Uniform2754LatePrefixReturn

/-! Every noncentral service has a long lift before paying the next bit. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000

private theorem otherLift {x y : Site} {b : Bool} (ne : x ≠ y)
    (p : Pair x (Alias29.step y b)) :
    Geometry.same x.val (y.val + 1024 + b.toNat) := by
  have equalBit (e : Alias29.step y b = Alias29.step x b) : False := by
    have h := Geometry.childInjective (eqChild _ _ _ _ e)
    unfold Geometry.same at h
    exact ne (Fin.ext (by omega))
  have diff : Alias29.step y b = Alias29.step x (!b) := by
    rcases p with e|e <;> cases b <;> first | exact e | exact (equalBit e).elim
  apply (Geometry.otherParent (by unfold Geometry.bit; cases b <;> decide : Geometry.bit b.toNat)).mp
  rw [show 1 - (b.toNat : ℤ) = (!b).toNat by cases b <;> decide]
  exact (eqChild _ _ _ _ diff).symm

/-- A direct service from any parent other than the center needs distance 1024. -/
theorem alternateDistance (w : Path) (t : ℕ) {u : Site}
    (off : u ≠ w.site t) (p : Pair u (Sibling w t)) :
    distanceAtLeast (w.site t) u GoalSite.alternate.distance := by
  have parent := otherLift off (b:=!(w.dir t)) p
  intro d h _
  unfold shifted Geometry.same at h
  unfold Geometry.same at parent
  change 1024 ≤ d.natAbs
  have bound (a : Bool) : a.toNat ≤ 1 := by cases a <;> decide
  have := bound (!(w.dir t))
  omega

/-- The inner Immediate helper is at least 1024 away. The other is at least 1023 away. -/
theorem pairDistance (w : Path) (t : ℕ) {u : Site} (b : Bool)
    (off : u ≠ Sibling w t) (p : Pair u (Alias29.step (Sibling w t) b)) :
    distanceAtLeast (w.site (t+1)) u (if b = w.dir t then 1024 else 1023) := by
  have parent := otherLift off p
  intro d h _
  rw [w.follows] at h
  unfold shifted Geometry.same at h
  unfold Geometry.same Sibling at parent
  simp only [Alias29.step] at parent h
  cases bit : w.dir t <;> cases b <;> simp [bit] at parent h ⊢ <;> omega

/-- Immediate's two children need two different helpers if the sibling is absent. -/
theorem pairDistinct (s : Site) {u v : Site} (off : u ≠ s)
    (p : Pair u (Alias29.step s false)) (q : Pair v (Alias29.step s true)) : u ≠ v := by
  intro e
  rw [← e] at q
  exact off (pairParent (b:=false) p q)

#print axioms alternateDistance
#print axioms pairDistance
#print axioms pairDistinct
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
