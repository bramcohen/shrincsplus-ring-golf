import Uniform2752NonceWinnerBasis

/-! NonceReleaseColumns2752. -/
set_option autoImplicit false
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Alias29.U2752.Coupled (Adaptive destFull dest_fresh dest_same Cells exchange sum_transfer)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (ActionRate actionTable2752 actionTable2752_valid)
open ShrincsGolf ShrincsGolfCandidate.S2795.Wire
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport (original)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000
set_option exponentiation.threshold 550
open Channel
open Short2755.Primary.RootGame.Alias29.External.Projection (frame frame_eq msg words)
open _root_.Alias29.TableRun
open Short2755.Primary.RootGame
open Short2755.Primary.RootGame.Alias29.External.Stopped.Reader
open Short2755 Short2755.Primary
open Windows RateAudit Counter92 Finset
open OracleComp OracleComp.EvalDist
open scoped ENNReal
open Channel.Live

open _root_.Alias29.Contest
open Alias29.U2752.PlayerPath (hits hitPairs pair_count)





variable {sz : Sizes} {K : Type}


namespace FamilyColumns

structure Column where
  C : Type
  decode : Query → Option C
  Presc : C → Prop
  word : C → BitVec 256

variable {m : ℕ}

def project (f : Fin m → Family sz K) (k : Fin m) : Column :=
  ⟨(f k).C,(f k).decode,(f k).Presc,(f k).word⟩

variable (fams : Fin m → Column)

def chooseCell (q : Query) : Option (Σ k, (fams k).C) :=
  @dite _ (∃ k : Fin m, ∃ c, (fams k).decode q = some c) (Classical.propDecidable _)
    (fun h => some ⟨h.choose, h.choose_spec.choose⟩) (fun _ => none)


def isFree (q : Query) : Prop :=
  ∃ s, chooseCell fams q = some s ∧ ¬ (fams s.1).Presc s.2

variable (Δ : Deep sz K) (bg : Query → BitVec 256) (sk : SecretKey)

def place (Tf : Query → BitVec 256) (q : Query) : BitVec 256 :=
  match deepAt Δ q with
  | some c => @ite _ (kind Δ c.1 ≠ .seed ∧ c.2 = gen Δ c.1) (Classical.propDecidable _)
      (Δ.D c.1 (Δ.U c.1)) (Tf q)
  | none => match chooseCell fams q with
    | some s => @ite _ ((fams s.1).Presc s.2) (Classical.propDecidable _) ((fams s.1).word s.2) (Tf q)
    | none => @ite _ (Gen sk q) (Classical.propDecidable _) (Tf q) (bg q)


variable {f g : Fin m → Family sz K}

theorem N1_eq (same : project f = project g) : N1 f = N1 g := by
  ext q
  rw [mem_N1,mem_N1]
  change isFree (project f) q ↔ isFree (project g) q
  rw [same]

theorem place_eq (Tf : Query → BitVec 256) (same : project f = project g) :
    placeT f Δ bg sk Tf = placeT g Δ bg sk Tf := by
  change place (project f) Δ bg sk Tf = place (project g) Δ bg sk Tf
  rw [same]

#print axioms N1_eq
#print axioms place_eq
end FamilyColumns
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
