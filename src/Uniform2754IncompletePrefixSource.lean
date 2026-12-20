import Uniform2754IncompletePrefixLatest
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

open OrbitLimits
namespace Stem

structure Source (q : ℕ) where
  target : Ticket → Prop
  prior : Family q
  sample : Ticket
  frame : FrameOf
  marks : OrbitLimits.Demand q
  early : ∀ z ∈ marks, z.i < 11

namespace Source
variable (d : Source q)

def stem (k : Fin 3) (j : Fin 44) (L : ℕ) : Stem q :=
  ⟨fun x => d.target x ∧ firstFrame k x j.val = firstFrame k d.sample j.val,
    markedHistory d.prior d.marks k d.sample j.val,d.frame,L⟩

structure Ready (k : Fin 3) (j : Fin 44) : Prop where
  target : Exposed k (j.val+1) d.target
  prior : ∀ i, Exposed k (j.val+1) (d.prior i)
  free : loose (PathBill.used (j.val+1)) d.target
  helpers : ∀ i, loose (PathBill.used (j.val+1)) (d.prior i)

theorem known (time : j.val+1+11 ≤ 46) (ok : d.Ready k j) :
    (d.stem k j L).Known k (j.val+1) := by
  refine ⟨ok.target.both (OrbitLimits.Suffix.frameStable (by omega) k d.sample),
    fun i => ?_,freeTarget k d.sample j.val ok.free,freeMarked d.marks k d.sample j.val ok.helpers⟩
  exact (release (r:=d.sample) time d.early ok.prior i).later (stopped d.early i)

#print axioms known
end Source
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
