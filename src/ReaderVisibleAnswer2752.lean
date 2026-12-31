import Uniform2752CoupledUpper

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

set_option autoImplicit false
variable {sz : Sizes} {K : Type} {m : ℕ}

theorem gateOther_eq_of_columns {F G : Fin m → Family sz K}
    {b c : Query → BitVec 256} (fam : F = G) (bg : b = c) :
    gateOther F b = gateOther G c := by
  subst G
  subst c
  rfl

def UData.showsWord (U : UData sz) (es : History sz) (q : Query) : Prop :=
  (U.chain q ∧ U.uavail es q = true ∧ U.phys q) ∨
  (¬ U.chain q ∧ U.fixedP q)

theorem UData.answer_form (U : UData sz) (es : History sz) (q : Query) :
    U.ans es q = if U.showsWord es q then some (U.W q) else none := by
  by_cases h : U.chain q
  · by_cases a : U.uavail es q = true
    · by_cases p : U.phys q <;> simp [UData.ans, UData.showsWord, h, a, p]
    · simp [UData.ans, UData.showsWord, h, a]
  · simp [UData.ans, UData.showsWord, h]

theorem UData.answer_eq_iff (U V : UData sz) (es : History sz) (q : Query) :
    U.ans es q = V.ans es q ↔
      (U.showsWord es q ↔ V.showsWord es q) ∧
      (U.showsWord es q → U.W q = V.W q) := by
  rw [U.answer_form, V.answer_form]
  by_cases h : U.showsWord es q <;> by_cases k : V.showsWord es q <;> simp [h,k]

#print axioms gateOther_eq_of_columns
#print axioms UData.answer_form
#print axioms UData.answer_eq_iff
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
