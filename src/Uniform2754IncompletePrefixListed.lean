import Uniform2754IncompletePrefixCylinder
import Uniform2754IncompleteStoppedWeights
import Uniform2754ChainRepairGapPhysical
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

namespace Stem
variable {x : Ticket} {b : Bucket q} {d : ↥(Layout.catalog j k L q)}

theorem populationListed (e : population d (b,x)) :
    GapReceipt.Listed (firstFrame k x j.val) (Event.tapes k b) (j.val+1) 11 d.val.marks := by
  intro m hm
  have ok := (Layout.fitsSample d).allowed m hm
  exact ⟨ok.1,ok.2.1,ok.2.2.1,e.2.2 m hm⟩

theorem populationCover (hn : 0 < q) (e : population d (b,x)) :
    ∃ z ∈ Stopped.family k x hn j.isLt, Uniform2754.HighSource.history z.box b ∧
      GapReceipt.Listed (firstFrame k x j.val) (Event.tapes k b) (j.val+1) 11 d.val.marks := by
  let source : {b : Bucket q // Stopped.prefixEvent k j.val x b} := ⟨b,e.1⟩
  exact ⟨Stopped.fromPrefix k x hn j.isLt source,mem_image_of_mem _ (mem_univ source),
    (Stopped.planOf hn source.property).contains,populationListed e⟩

#print axioms populationCover
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
