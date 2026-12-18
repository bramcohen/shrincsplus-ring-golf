import Uniform2754TransportBottomDriverOuterDecoder
import Uniform2754TransportBottomDriverOuterApply
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census Batch ShrincsGolfCandidate.CodeW
open _root_.Short2755.Primary.Grid.Join.Measure
open _root_.Alias29.U2754.Digest (Answer Carry Ticket Place odds oneDraw exactDraw)
open CellChoice.Build
open KeyTail
open Distinct Reentry Reentry.Ledger2754 Coverage Credit Shared Grid.Join.CoverageSplit Moment AllRows Gain CellChoice.Prefix
open Wide.Scan2754 (Input event event_mono collect gathered collect_start atPlace marginal_eq)
open Final2754
open Projection _root_.Alias29.TableRun
open _root_.Uniform2754.Compiler.Tape.Outer
namespace Physical

open _root_.Uniform2754.Compiler (Channel)
open _root_.Uniform2754.Compiler.Tape (Config)
open _root_.Uniform2754.Menu (Label)
open _root_.Uniform2754.Menu.Transport.QueueSite (Coord)
open _root_.Uniform2754.Menu.Transport.QueueSite.Layout.Bottom.Active (Data Owner)
structure Basis where
  z : _root_.Uniform2754.Compiler.Tape.Config
  source : Data → z.Outcome → (Owner z.m × Coord → Finset _root_.Uniform2754.Menu.Label) → Channel z.sz (Owner z.m × Coord)
  t : Carry
def Basis.value (p : Basis) : Input :=
  ⟨p.t,pure false,by rw [expectedValue_pure,ind_of_not (by decide : ¬false=true)]; exact bot_le⟩
def Basis.scene (p : Basis) (f : Failures) : Scene :=
  if h : strong f then
    ⟨p.z,p.source,(postedMasked p.value f h).game,decodeLaw (decoder p.value f),normal_decoder _ _ h,rfl⟩
  else if z : usable f then
    ⟨p.z,p.source,Wide.Scan2754.game (Wide.data z) p.value,decodeLaw (decoder p.value f),
      rare_decoder _ _ h z,rfl⟩
  else
    let g := Spec.game ⟨p.value,Search.bare⟩
    ⟨p.z,p.source,g,accDist (config g),rfl,rfl⟩
theorem Basis.main_game (p : Basis) (f : Failures) (h : strong f) :
    (p.scene f).game = (postedMasked p.value f h).game := by rw [Basis.scene,dif_pos h]
theorem Basis.rare_game (p : Basis) (f : Failures) (h : ¬strong f) (z : usable f) :
    (p.scene f).game = Wide.Scan2754.game (Wide.data z) p.value := by rw [Basis.scene,dif_neg h,dif_pos z]
#print axioms Basis.scene

end Physical
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
