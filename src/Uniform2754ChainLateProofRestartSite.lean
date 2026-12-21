import Uniform2754ChainLateProofPointRate

/-! Sites used in a direct or paired restart. The pair member indexed
by the target direction is the inner one. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover

def alternate (z : Site) (b : Bool) := ringSite (z.val+1024+b.toNat)

theorem alternateStep (z : Site) (b : Bool) :
    Alias29.step (alternate z b) (!b) = Alias29.step z b := by
  apply Fin.ext
  simp only [Alias29.step,alternate,ringSite]
  rw [Nat.add_mod, Nat.mul_mod_mod,←Nat.add_mod]
  cases b <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_true,Bool.toNat_false] <;>
    omega

theorem parentUnique {x y : Site} {b : Bool} (h : Alias29.step x b = Alias29.step y b) :
    x = y := by
  have q := Geometry.childInjective (eqChild _ _ _ _ h)
  unfold Geometry.same at q
  apply Fin.ext
  omega

theorem ringFar (a n D : ℕ) (lo : D ≤ n) (hi : n+D ≤ 2049) :
    distant (ringSite a) (ringSite (a+n)) D := by
  have shift : ringSite (a+n) = ringSite (a%2049+n) := Fin.ext (Nat.mod_add_mod _ _ _).symm
  rw [shift]
  generalize h : a%2049 = u
  have hu : u < 2049 := h ▸ Nat.mod_lt _ (by decide)
  unfold distant forward ringSite
  dsimp
  rw [h]
  omega

theorem alternateFar (z : Site) (b : Bool) : distant z (alternate z b) 1024 := by
  have hz : ringSite z.val = z := Fin.ext (Nat.mod_eq_of_lt z.isLt)
  unfold alternate
  rw [Nat.add_assoc]
  simpa only [hz] using ringFar z.val (1024+b.toNat) 1024 (by omega) (by cases b <;> decide)

theorem pairFar (w : Path) (t : ℕ) (b : Bool) :
    distant (w.site (t+1)) (alternate (Sibling w t) b)
      (if b = w.dir t then 1024 else 1023) := by
  rw [Path.follows]
  let a := 2*(w.site t).val
  let d := w.dir t
  have shift : alternate (Sibling w t) b =
      ringSite (a + (!d).toNat + 1024 + b.toNat) := by
    apply Fin.ext
    simp only [alternate,Sibling,ringSite,Alias29.step,a,d,Nat.add_assoc,Nat.mod_add_mod]
  rw [shift]
  change distant (ringSite (a+d.toNat)) _ (if b = d then 1024 else 1023)
  let m := (!d).toNat+1024+b.toNat-d.toNat
  rw [show a + (!d).toNat + 1024 + b.toNat = a+d.toNat+m by
    unfold m; cases d <;> simp only [Bool.not_true,Bool.not_false,Bool.toNat_false,
      Bool.toNat_true] <;> omega]
  apply ringFar <;> unfold m <;> cases d <;> cases b <;> decide

theorem pairFixed {w y : Path} {t : ℕ} {b : Bool}
    (ne : y.site (t+1) ≠ Sibling w t)
    (h : Pair (y.site (t+1)) (Alias29.step (Sibling w t) b)) :
    y.site (t+1) = alternate (Sibling w t) b :=
  parentUnique ((altBit ne h).trans (alternateStep _ _).symm)

theorem directFixed {w y : Path} {t : ℕ} {u : Bool} (h : directObservation w y t u) :
    y.site t = w.site t ∨ y.site t = alternate (w.site t) (!(w.dir t)) := by
  have send : Pair (y.site t) (Alias29.step (w.site t) (!(w.dir t))) := by
    cases u
    · change Alias29.step (y.site t) (!(y.dir t)) = Sibling w t at h
      change Pair _ (Sibling w t)
      rw [←h]
      exact pairStep _ _
    · change y.site (t+1) = Sibling w t at h
      change Pair _ (Sibling w t)
      rw [←h,Path.follows]
      exact pairStep _ _
  by_cases e : y.site t = w.site t
  · exact .inl e
  exact .inr (parentUnique ((altBit e send).trans (alternateStep _ _).symm))

#print axioms pairFar
#print axioms directFixed
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
