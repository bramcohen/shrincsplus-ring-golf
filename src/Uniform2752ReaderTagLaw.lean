import Uniform2752ReaderSelectorDraw
import Uniform2752ReaderTagBlock
import Uniform2752ReaderTagSupport
import Uniform2752ReaderTagRoot

/-! ReaderTagLaw2752 §§2–3. The finite construction for the key of
preparedReader. Both distribution statements refer to a projection
of one measure. They are the interface to the separate measure proof. -/
namespace Uniform2752.Reader.Prep.TagLaw
open ShrincsGolf Alias29.U2754.Images Alias29.Shortage
open Short2755.Primary.RootGame.Alias29.External
open Uniform2752.Reuse.Mask (avgKeys nu)
open OracleComp OracleSpec OracleComp.EvalDist
open scoped Classical ENNReal
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 550
attribute [local irreducible] unpackCoefficients

variable (D : Finset Query)
abbrev Key := RawTable × Experiment.Seed D

def atom (k : Key D) : ℚ :=
  1 / ((Root.layouts unpackCoefficients : ℚ) * Root.fibre unpackCoefficients k.1 *
    Fintype.card SecretKey * (2^256 : ℚ)^D.card)

theorem point_eq (k : Key D) : Root.point unpackCoefficients k = atom D k := by
  unfold Root.point Root.prior atom
  have count : Fintype.card (D → Ans) = (2^256 : ℕ)^D.card := by
    rw [Fintype.card_fun,Fintype.card_coe]
    exact congrArg (fun n : ℕ => n ^ D.card) (Fintype.card_bitVec 256)
  rw [count,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,div_mul_div_comm,one_mul]

variable {Ω : Type} (μ : ProbComp Ω) (source : Ω → Key D)

structure Marginal : Prop where
  projection : (source <$> μ) = avgKeys nu (Experiment.original D)
  at_key : ∀ k, Pr[= k | (source <$> μ)] = ENNReal.ofReal (atom D k : ℝ)

variable (coin : Draw) (tree : RawTable × SecretKey → coin.I → Block (D → Ans))

abbrev leaves := Root.leaves unpackCoefficients coin tree

theorem mass (k : Key D) : (leaves D coin tree).mass k = atom D k :=
  (Root.mass unpackCoefficients coin tree k).trans (point_eq D k)

theorem rep (law : Marginal D μ source) :
    (leaves D coin tree).Represents (avgKeys nu (Experiment.original D)) := by
  intro k
  rw [← law.projection, law.at_key, mass]

variable (usable : Key D → Prop)
    (sel : (leaves D coin tree).LiveLeaf usable → Draw)

def tags := (leaves D coin tree).tags usable sel

theorem prepared (law : Marginal D μ source) :
    (tags D coin tree usable sel).Represents (avgKeys nu (Experiment.original D)) ∧
    (∀ k, (tags D coin tree usable sel).live k → usable k) ∧
    (∀ k, usable k → 0 < (tags D coin tree usable sel).mass k →
      (tags D coin tree usable sel).live k) :=
  ⟨rep D μ source coin tree law, Leaves.hu _ usable sel, Leaves.full _ usable sel⟩

theorem positive (b : (tags D coin tree usable sel).B) :
    0 < (tags D coin tree usable sel).w b :=
  Leaves.price_pos (leaves D coin tree) usable sel (Root.positive unpackCoefficients coin tree) b

end
end Uniform2752.Reader.Prep.TagLaw
