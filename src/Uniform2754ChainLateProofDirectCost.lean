import Uniform2754ChainLateProofRestartSite
import Uniform2754ChainLateProofFaceFee

/-! A direct activation is a hit, a centered pass, or a far pass.
Only the last case incurs an extra. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover

def directOffset (a d u : Bool) := if u then 1 else if d = a then 0 else 2

theorem directTable : ∀ flip a d u : Bool,
    (directGap flip a d u).natAbs = directOffset a d u := by decide +kernel

variable {k : Fin 3} {x y : Ticket} {t : ℕ} {u : Bool}

theorem directTurn {w z : Path} (h : directObservation w z t u) :
    z.site t = w.site t ↔ (if u then z.dir t else !(z.dir t)) = !(w.dir t) := by
  have e : Alias29.step (z.site t) (if u then z.dir t else !(z.dir t)) =
      Alias29.step (w.site t) (!(w.dir t)) := by
    cases u
    · exact h
    · change z.site (t+1) = Sibling w t at h
      rw [Path.follows] at h
      exact h
  constructor
  · intro same
    rw [same] at e
    exact stepChoice e
  · intro dir
    rw [dir] at e
    exact parentUnique e

theorem directCost (j : ℕ) (obs : directObservation (Event.path k x) (Event.path k y) t u) :
    rawFactor k x y j (t+1) =
      if u = false ∧ ¬together k x y t then 2 else 1 := by
  have h := directSite _ _ t j u obs
  obtain ⟨lo,hi,_⟩ := directCheck (!((Event.path k x).dir j))
    ((Event.path k x).dir t) ((Event.path k y).dir t) u
  rw [faceFee (by omega) (by omega) (by omega) h,directTable]
  unfold together
  rw [directTurn obs]
  cases u <;> cases (Event.path k y).dir t <;> cases (Event.path k x).dir t <;>
    norm_num [directOffset,releaseFee]

theorem directJoins (obs : directObservation (Event.path k x) (Event.path k y) t u) :
    together k x y (t+1) ↔ u = false ∧ together k x y t := by
  have h := directSite _ _ t t u obs
  obtain ⟨lo,hi,_⟩ := directCheck (!((Event.path k x).dir t))
    ((Event.path k x).dir t) ((Event.path k y).dir t) u
  have hc := faceCenter (k:=k) (x:=x) (y:=y) (j:=t) (r:=t+1)
    (d:=directGap (!((Event.path k x).dir t)) ((Event.path k x).dir t)
      ((Event.path k y).dir t) u) (by omega) (by omega) h
  rw [hc,←Int.natAbs_eq_zero,directTable]
  unfold together
  rw [directTurn obs]
  cases u <;> cases (Event.path k y).dir t <;> cases (Event.path k x).dir t <;>
    simp [directOffset]

#print axioms directCost
#print axioms directJoins
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
