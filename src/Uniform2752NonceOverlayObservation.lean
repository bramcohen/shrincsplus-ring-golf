import Uniform2752NonceOverlayRanks

/-! NonceOverlayCache2752. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open ShrincsGolf OracleComp
open Uniform2754.Compiler
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.FitsCert (P)
open CappedWriter (Trial size programs)
open Channel Channel.Live
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000
set_option synthInstance.maxSize 35000
set_option synthInstance.maxHeartbeats 200000
open Uniform2752.Reader.PM
open _root_.Alias29.U2754.Images
attribute [local irreducible] _root_.Alias29.U2754.Images.Bank.book
open Installed
variable {V : Type} {d : Menu V} {S : Loc → BitVec 256} {h H : Hash}
    {sk : SecretKey} {G : ReaderGateP size Empty V} {D : Finset Query}


open Uniform2754.Calls.Wire (Ring widen)
open Physical (packed)
variable {p : P} (a : Attached d S h sk G) (keep : Keeps G D H)
    (hb : Bank.book ⊆ D) (off : ¬ d.active p)

namespace Count.Ordered
open RiscvZkvm.Rv64


variable {g : Hash} (pass : ∀ q, H q = h q → g q = h q)

variable {b : MachineState} {W : Prop} {r : Snapshot p}

include a keep hb pass in
theorem passActive (fixed : DirectGate.Fixed d)
    (ok : observed p (ordinaryZeros S h p) h b W = some r)
    (seen : ∀ o t i, r.present o t i → ExaminedRank d S h p o t i) :
    observed p (ordinaryZeros S g p) g b W = some r := by
  unfold observed at ok ⊢
  obtain ⟨_,checked,_⟩ := checkedSome ok
  refine replayAllowed ok checked.2.1 (fun o t k i mem =>
    (passExamined a keep hb pass (seen o t i mem) k).symm) ?_
  intro q hit
  rw [passZeros a keep hb pass p]
  apply Eq.symm
  apply passFocused pass
  rcases hit with pub|⟨o,t,i,k,mem,rfl⟩
  · rw [focusedSame _ _ (.inl pub),focusedSame _ _ (.inl pub)]
    exact DirectGate.read a keep hb fixed pub.1
  · have z : physicalZeros sk H p = ordinaryZeros S h p := by
      rw [actualZeros a keep hb p,Physical.siteZeros,a.quarter] <;> rfl
    have eq := focusedRank a keep hb (seen o t i mem) k
    rw [z] at eq
    exact eq

#print axioms passActive
end Count.Ordered
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
