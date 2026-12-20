import Uniform2754IncompleteWaveRepairBack
import Uniform2754IncompleteWaveChainBack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteLaw (spec28 spec32)
open _root_.Uniform2754.IncompleteRows (Row)
variable {k : Fin 3} {B : ℕ}

theorem paysWave (A : Row t) (branch : B = 28 ∨ B = 32) (small : n ≤ 28)
    (mono : ∀ r, Monotone (A.roots.up r)) (c : Checks A.roots)
    (ok : Terminal.Rates A.roots) (check : SeedChecks)
    (mid : Matches spec28 midCode) (lastOk : Matches spec32 lastCode) : PaysCut A k n B :=
  Itinerary.paysBridge A branch small mono c ok check mid lastOk
    (Itinerary.bridgeOfLegs branch
      (Leg.oneOfRepair (.inr rfl) (Leg.repairBack le_rfl))
      (fun _ => Leg.oneOfRepair (.inl rfl) (Leg.repairBack (by decide))))

#print axioms paysWave
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
