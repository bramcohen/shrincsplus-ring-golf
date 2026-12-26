import Uniform2752FinalPOuterDecoderP
import Uniform2754TransportBottomDriverOuterTier

/-!
Statement and proofs; built by the lead before landing.

Statement first. The P-line twin of `Physical.Basis` (Uniform2754TransportBottomDriverOuterTier, on main): `Physical.BasisP P` has the fields `z`, `source` of `Basis` and `t : _root_.Alias29.U2754.DigestP.Carry P`;
`BasisP.value P p : Wide.Scan2754P.Input P := ⟨p.t, pure false, _⟩` (the proof of `Basis.value`), and `BasisP.scene p f : Outer.Scene` with the three branches of `Basis.scene` (strong, usable, otherwise) on the P games:
`(Strong2754P.postedMasked P p.value f h).game`, `Wide.Scan2754P.game P (Wide.data z) p.value`, `Strong2754P.Spec.game ⟨p.value, Search.bare⟩`, with `dist := decodeLaw (decoderP P p.value f)` in the first two
(`normal_decoderP`, `rare_decoderP`) and `accDist (config g)` in the third. Theorems (rewrites, as the landed ones):
`BasisP.main_game p f (h : strong f) : (p.scene f).game = (Strong2754P.postedMasked P p.value f h).game`,
`BasisP.rare_game p f (h : ¬strong f) (z : usable f) : (p.scene f).game = Wide.Scan2754P.game P (Wide.data z) p.value`.
So `mainGame`/`rareGame` of `comparison_of_records` become these two rewrites once the records are built from `BasisP.scene` (the P-twin chain follows).
Adapted from `Uniform2754TransportBottomDriverOuterTier` (`Basis`, `Basis.value`, `Basis.scene`, `main_game`, `rare_game`); changes: `Basis` is indexed by the scan point (the carry `t` is the P carry), the games and decoder are the P ones.
Open inputs: none (a structure, two definitions and two rewrites). Joint satisfiability: any `z`, `source`, `t`.
-/
set_option autoImplicit false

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

structure BasisP (P : _root_.Alias29.U2754.DigestP.Point) where
  z : _root_.Uniform2754.Compiler.Tape.Config
  source : Data → z.Outcome → (Owner z.m × Coord → Finset _root_.Uniform2754.Menu.Label) → Channel z.sz (Owner z.m × Coord)
  t : _root_.Alias29.U2754.DigestP.Carry P

def BasisP.value {P : _root_.Alias29.U2754.DigestP.Point} (p : BasisP P) : Wide.Scan2754P.Input P :=
  ⟨p.t,pure false,by rw [expectedValue_pure,ind_of_not (by decide : ¬false=true)]; exact bot_le⟩

def BasisP.scene {P : _root_.Alias29.U2754.DigestP.Point} (p : BasisP P) (f : Failures) : Scene :=
  if h : strong f then
    ⟨p.z,p.source,(Strong2754P.postedMasked P p.value f h).game,decodeLaw (decoderP P p.value f),
      normal_decoderP P _ _ h,rfl⟩
  else if z : usable f then
    ⟨p.z,p.source,Wide.Scan2754P.game P (Wide.data z) p.value,decodeLaw (decoderP P p.value f),
      rare_decoderP P _ _ h z,rfl⟩
  else
    let g := Strong2754P.Spec.game (⟨p.value,Search.bare⟩ : Strong2754P.Spec P)
    ⟨p.z,p.source,g,accDist (config g),rfl,rfl⟩

theorem BasisP.main_game {P : _root_.Alias29.U2754.DigestP.Point} (p : BasisP P) (f : Failures) (h : strong f) :
    (p.scene f).game = (Strong2754P.postedMasked P p.value f h).game := by rw [BasisP.scene,dif_pos h]

theorem BasisP.rare_game {P : _root_.Alias29.U2754.DigestP.Point} (p : BasisP P) (f : Failures) (h : ¬strong f) (z : usable f) :
    (p.scene f).game = Wide.Scan2754P.game P (Wide.data z) p.value := by rw [BasisP.scene,dif_neg h,dif_pos z]

#print axioms BasisP.scene
#print axioms BasisP.main_game
#print axioms BasisP.rare_game
end Physical
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754
