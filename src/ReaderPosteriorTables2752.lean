import ReaderQuarterShift2752
import ReaderInstalledMessage2752

/-! Cleaned tables for the posterior decoder. See ReaderPosteriorStatements2752. -/
namespace Uniform2752.Reader.ConcreteKernel
open Finset ShrincsGolf
open Short2755.Primary.RootGame.Counter92 (Salt)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (Loc)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed (ringQuery)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical (isQuarter)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed (msg_low)
open Uniform2752.Reader.QuarterShift (phiShift phiShift_mask)
open scoped Classical
noncomputable section
set_option autoImplicit false

def msgCoordinates : Finset Query :=
  (Finset.univ : Finset (Salt × Message)).image (fun rm => msg rm.1 rm.2)

variable {D : Finset Query}

def spliceMsg (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    Tables D :=
  fun q => if held : q.val ∈ msgCoordinates then dummy ⟨q.val, held⟩ else h q

def cleanTab (h : Tables D) : Tables D :=
  fun q => if q.val.2.toNat % 256 = 3 then 0 else Uniform2752.Reader.PM.mask h q

theorem cleanTab_phiShift (book : ∀ r, isQuarter r → ringQuery r ∈ D)
    (S : Loc → BitVec 256) (h : Tables D) :
    cleanTab (phiShift D book S h) = cleanTab h := by
  funext q
  unfold cleanTab
  rw [phiShift_mask]

theorem cleanTab_spliceMsg (h : Tables D) (dummy : ↥msgCoordinates → BitVec 256) :
    cleanTab (spliceMsg h dummy) = cleanTab h := by
  funext q
  by_cases low : q.val.2.toNat % 256 = 3
  · simp [cleanTab, low]
  · have off : q.val ∉ msgCoordinates := by
      intro held
      unfold msgCoordinates at held
      obtain ⟨rm, _, atq⟩ := Finset.mem_image.mp held
      have eq := congrArg (fun x : Query => x.2.toNat % 256) atq
      exact low (eq.symm.trans (msg_low rm.2 rm.1))
    simp [cleanTab, low, Uniform2752.Reader.PM.mask, spliceMsg, off]

#print axioms cleanTab_phiShift
#print axioms cleanTab_spliceMsg
end
end Uniform2752.Reader.ConcreteKernel
