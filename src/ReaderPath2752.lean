import ReaderSupply2752

/-! Shared support for the population reader path. -/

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

/-- `m = ⌈2^64/131⌉ / 2^185`. -/
def readerM : ℚ := ((2^64 + 130) / 131 : ℕ) / 2^185
def readerGamma : ℚ := readerM / (1 - 24 * readerM)
def readerGamma' : ℚ := (1 + 1/2^60) * readerGamma

theorem gamma_absorb : 0 ≤ readerGamma ∧
    (1 + 119808 * Short2755.Windows.floorQ) * readerGamma ≤ readerGamma' := by
  have m0 : 0 ≤ readerM := by unfold readerM; positivity
  have m1 : 24 * readerM < 1 := by unfold readerM; norm_num
  have g0 : 0 ≤ readerGamma := by unfold readerGamma; exact div_nonneg m0 (by linarith)
  refine ⟨g0, ?_⟩
  unfold readerGamma'
  apply mul_le_mul_of_nonneg_right _ g0
  unfold Short2755.Windows.floorQ
  norm_num

theorem sum_sub_le {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) (F : Ω₀ → ℚ) (h0 : ∀ ω, 0 ≤ F ω) :
    (∑ ω : {ω // Us ω}, F ω.1) ≤ ∑ ω, F ω := by
  rw [← Fintype.sum_subtype_add_sum_subtype Us F]
  have : 0 ≤ ∑ ω : {ω // ¬ Us ω}, F ω.1 := Finset.sum_nonneg fun ω _ => h0 ω.1
  linarith

theorem sum3_sub_le {Ω₀ : Type} [Fintype Ω₀] (Us : Ω₀ → Prop) {H : ℕ} (g : Ω₀ → Fin H → Fin H → ℚ)
    (h0 : ∀ ω a s, 0 ≤ g ω a s) :
    (∑ ω : {ω // Us ω}, ∑ a, ∑ s, g ω.1 a s) ≤ ∑ ω, ∑ a, ∑ s, g ω a s :=
  sum_sub_le Us (fun ω => ∑ a, ∑ s, g ω a s) fun ω =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun s _ => h0 ω a s

theorem sum_floor_const (c : ℚ) :
    (∑ _a : Fin (2^128), ∑ _s : Fin (2^128), Short2755.Windows.floorQ * c) = 2^128 * c := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold Short2755.Windows.floorQ
  push_cast
  ring

#print axioms gamma_absorb
#print axioms sum_sub_le
#print axioms sum3_sub_le
#print axioms sum_floor_const
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
