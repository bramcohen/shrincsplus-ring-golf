import Uniform2752NonceAcrossScan
import Uniform2752NonceMixedReturn

/-! Reduce synthetic progress to matches. See NonceAcrossScan2752. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached.Route (height)
open Stores.Owner.Heap (endAt limitAt)
open Cache (Slot)
open Reserve (rank)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
  (vectorAt physicalZeros)
set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3000000

variable {x : Paid} {g : Hash} {a b b₀ d w y z : MachineState} {target : ℕ}
  (f : Front x d w target y z a b₀) (start : LocalSeek x.p target b)
  (same : vectorAt x.p (physicalZeros x.sk x.h x.p) x.h = vectorAt x.p (_root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.canonical x.p) g)
  (agree : ∀ Q, _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count.Ordered.publicAt x.p Q → g Q = x.h Q)
include f start same agree

theorem acrossTip {A c : ℕ → ℕ} {L : Finset (Slot (height x.p))} {s t : MachineState} {j : ℕ}
    (a' : SeekingFor (mixedMenu a b) x A c L s t j) (leaf : (height x.p).count ≤ j) (room : endAt s j < limitAt s j)
    (held : Held a b s t) (ih : AcrossSmaller (mixedMenu a b) x g (height x.p) a b (rank A c L s j)) :
    AcrossWithin x g a b s t (rank A c L s j) := by
  have old := a'.both
  have free := old.room a'.lo a'.hi room
  obtain ⟨i,run,pc,ptr,one⟩ := tipTest old.left a'.pc a'.ptr leaf a'.hi room
  obtain ⟨o,run',pc',ptr',two⟩ := tipTest old.right a'.pc' a'.ptr' leaf a'.hi free
  have enter := acrossStatic x g run run' one two (by rw [pc]; cases height x.p <;> decide) (pc'.trans pc.symm)
  have here := enter.held held
  have now := old.same one two
  have left : AtTip (height x.p) c i j :=
    ⟨now.left,now.space,menuParams f.pair.first here.left,pc,ptr,by
      simpa only [(sameFrames one two c j).finish,(sameFrames one two c j).limit] using room⟩
  have right : AtTip (height x.p) c o j :=
    ⟨now.right,now.other,menuParams start.start.choose_spec here.right,pc',ptr',now.room a'.lo a'.hi left.room⟩
  obtain ⟨u,v,len,M,walk,cut,cost⟩ := mixedTipReturn (x := x) rfl f.offers.1 start same agree here now leaf a'.hi left right
    (a'.spine.move (fun i _ _ _ => sameFrames one two c i))
    (a'.rest.move (fun i _ _ _ => sameFrames one two c i))
  rw [Reserve.rankSame (sameUpdate one)] at cost
  have next := ih (by omega : M < rank A c L s j) (walk.held here) cut
  exact (next.prepend (B := M+len) walk le_rfl).prepend enter (by omega)

theorem acrossProgress (handle : ∀ {B}, AcrossSmaller (mixedMenu a b) x g (height x.p) a b B → AcrossMatch (mixedMenu a b) x g (height x.p) a b B) :
    AcrossProgress (mixedMenu a b) x g (height x.p) a b := by
  intro s t B ih held state
  cases state with
  | fresh row => exact row.acrossRun held ih (handle ih)
  | @seek A c L j node =>
    have lo := node.lo
    have size : 3 < (height x.p).count := by cases height x.p <;> decide
    by_cases room : j = 1 ∨ endAt s j < limitAt s j
    · by_cases inner : j < (height x.p).count
      · cases node.rest j lo inner (by omega) with
        | idle l r => exact node.acrossDescend inner room l r ih held
        | paused deep draw seen l r =>
          exact node.acrossPaused inner room deep draw seen l r held ih (handle ih)
      · exact acrossTip f start same agree node (by omega) (by omega) held ih
    · exact node.acrossFull rfl (by omega) (by omega)

#print axioms acrossTip
#print axioms acrossProgress
end Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5.Live
