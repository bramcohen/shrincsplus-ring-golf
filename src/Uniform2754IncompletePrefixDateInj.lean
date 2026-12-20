import Uniform2754IncompletePrefixStopUnique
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

theorem dateInj (k : Fin 3) (j : Fin 44) (hn : 0 < q) (x : Ticket) (y : Bucket q) :
    Set.InjOn (fun z : Stopped.Term k q j.val x => z.state.r)
      (↑((Stopped.family k x hn j.isLt).filter
        (fun z => Uniform2754.HighSource.history z.box y)) : Set (Stopped.Term k q j.val x)) := by
  intro z hz w hw dates
  refine stopUnique k j hn x y hz hw (Prod.ext dates ?_)
  obtain ⟨mz,az⟩ := mem_filter.mp hz
  obtain ⟨mw,aw⟩ := mem_filter.mp hw
  obtain ⟨b,_,rfl⟩ := mem_image.mp mz
  obtain ⟨c,_,rfl⟩ := mem_image.mp mw
  let P := Stopped.planOf hn b.property
  let Q := Stopped.planOf hn c.property
  have u : Uniform2754.HighSource.history P.box y := az
  have v : Uniform2754.HighSource.history Q.box y := aw
  have eq : P.stop = Q.stop := dates
  change Stopped.innerOf hn j.val P.stop (P.incoming j.isLt).d =
    Stopped.innerOf hn j.val Q.stop (Q.incoming j.isLt).d
  rw [deltaUnique P Q j.isLt u v eq,eq]

#print axioms dateInj
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
