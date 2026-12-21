import Uniform2754ChainLateProofPendingFee
import Uniform2754ChainLateProofRestartSite
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover


def directLaneTurn (c center hit : Bool) := if center = hit then !c else c

def directPoint (s : Site) (c center : Bool) := if center then s else alternate s (!c)

theorem direct_direction {w y : Path} {t : ℕ} {hit : Bool}
    (obs : directObservation w y t hit) (center : Bool)
    (same : center = true ↔ y.site t = w.site t) :
    y.site t = directPoint (w.site t) (w.dir t) center ∧
    y.dir t = directLaneTurn (w.dir t) center hit := by
  have e : Alias29.step (y.site t) (if hit then y.dir t else !(y.dir t)) =
      Alias29.step (w.site t) (!(w.dir t)) := by
    cases hit
    · exact obs
    · change y.site (t+1) = Sibling w t at obs
      rw [Path.follows] at obs
      exact obs
  cases center
  · have ne : y.site t ≠ w.site t := fun h => Bool.false_ne_true (same.mpr h)
    have site := (directFixed obs).resolve_left ne
    refine ⟨site,?_⟩
    rw [site] at e
    have b := stepChoice (e.trans (alternateStep (w.site t) (!(w.dir t))).symm)
    cases hit <;> simpa [directLaneTurn] using b
  · have site := same.mp rfl
    refine ⟨site,?_⟩
    rw [site] at e
    have b := stepChoice e
    cases hit <;> simpa [directLaneTurn] using b

theorem direct_result {k : Fin 3} {x y : Ticket} {t : ℕ} {hit : Bool} (j : ℕ)
    (obs : directObservation (Event.path k x) (Event.path k y) t hit) (center : Bool)
    (same : center = true ↔ together k x y t) :
    (together k x y (t+1) ↔ center = true ∧ hit = false) ∧
    rawFactor k x y j (t+1) = (if center || hit then 1 else 2) := by
  have h := directSite _ _ t j _ obs
  obtain ⟨lo,hi,_⟩ := directCheck (!((Event.path k x).dir j)) ((Event.path k x).dir t)
    ((Event.path k y).dir t) hit
  have l := le_trans (by decide : (-4 : ℤ) ≤ -2) lo
  have r := hi.trans (by decide : (2 : ℤ) ≤ 4)
  rw [faceCenter (k:=k) (x:=x) (y:=y) (j:=j) (r:=t+1) l r h,
    faceFee (k:=k) (x:=x) (y:=y) (j:=j) (r:=t+1) (by omega) l r h,(direct_direction obs center same).2]
  generalize (Event.path k x).dir j = b
  generalize (Event.path k x).dir t = c
  cases b <;> cases c <;> cases center <;> cases hit <;>
    norm_num [directGap,directLaneTurn,shift,releaseFee]

#print axioms direct_direction
#print axioms direct_result
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
