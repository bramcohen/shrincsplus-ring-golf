import Uniform2754IncompletePrefixCatalog
import Uniform2754IncompletePrefixPresent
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

structure Basis (q : ℕ) where
  target : Ticket → Prop
  prior : Family q

def Basis.holds (b : Basis q) (z : Bucket q × Ticket) :=
  b.target z.2 ∧ Uniform2754.HighSource.history b.prior z.1

namespace Layout
variable (d : ↥(catalog j k L q))

def sample := (realized d.property).choose

theorem fitsSample : d.val.Fits j k L d.val.frame (sample d) := by
  obtain ⟨f,_,ok⟩ := (realized d.property).choose_spec
  rw [ok.frame]
  exact ok

def attach (b : Basis q) : Source q where
  target := b.target
  prior := b.prior
  sample := (sample d).2
  frame := d.val.frame
  marks := d.val.marks
  early := fun m hm => ((fitsSample d).allowed m hm).1

theorem attached {z : Bucket q × Ticket} {w : FrameOf} (e : runAt j k L w z)
    (ok : d.val.Fits j k L w z) (b : Basis q) (hb : b.holds z) :
    ((attach d b).stem k j L).here k z := by
  have frame := ok.first.trans (fitsSample d).first.symm
  exact ⟨e.1.1.1,⟨hb.1,frame⟩,OrbitLimits.Suffix.earlier hb.2 frame ok.observed⟩

#print axioms attached
end Layout
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
