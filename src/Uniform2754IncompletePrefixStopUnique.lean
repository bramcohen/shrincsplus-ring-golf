import Uniform2754IncompletePrefixStopState
import Uniform2754IncompletePrefixRawSample
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

namespace Stem.Layout
variable {i : ℕ} {x : Ticket} {b c y : Bucket q}

theorem deltaUnique (P : Stopped.Plan k i x b) (Q : Stopped.Plan k i x c) (hi : i < 44)
    (hy : Uniform2754.HighSource.history P.box y)
    (hz : Uniform2754.HighSource.history Q.box y) (eq : P.stop = Q.stop) :
    (P.incoming hi).d = (Q.incoming hi).d := by
  funext a
  have u := releaseDelta P hi hy a
  have v := releaseDelta Q hi hz a
  rw [eq] at u
  by_cases e : Q.stop a = 0
  · rw [if_pos e] at u v
    exact u.trans v.symm
  rw [if_neg e] at u v
  unfold Stopped.pin FrameOf.atSite Geometry.same at u v
  omega

theorem stopUnique (k : Fin 3) (j : Fin 44) (hn : 0 < q) (x : Ticket) (y : Bucket q) :
    Set.InjOn stopCode
      (↑((Stopped.family k x hn j.isLt).filter
        (fun z => Uniform2754.HighSource.history z.box y)) : Set (Stopped.Term k q j.val x)) := by
  intro z hz w hw code
  obtain ⟨mz,az⟩ := mem_filter.mp hz
  obtain ⟨mw,aw⟩ := mem_filter.mp hw
  obtain ⟨b,_,rfl⟩ := mem_image.mp mz
  obtain ⟨c,_,rfl⟩ := mem_image.mp mw
  let P := Stopped.planOf hn b.property
  let Q := Stopped.planOf hn c.property
  have u : Uniform2754.HighSource.history P.box y := az
  have v : Uniform2754.HighSource.history Q.box y := aw
  have eq : P.stop = Q.stop := congrArg Prod.fst code
  refine termExt code ?_ ?_ ?_ (deltaUnique P Q j.isLt u v eq)
  · change P.box = Q.box
    rw [rebuildBox P u,rebuildBox Q v,eq]
  · change univ.filter (fun a => P.stop a = 0) = univ.filter (fun a => Q.stop a = 0)
    rw [eq]
  change (P.incoming j.isLt).C = (Q.incoming j.isLt).C
  ext a
  rw [releaseCenter P _ u,releaseCenter Q _ v,eq]

#print axioms stopUnique
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
