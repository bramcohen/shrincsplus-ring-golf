import Uniform2752ReaderAugment
import Uniform2752ReaderBranchCount

/-! Realize the starts and options on every active tag and the
starts and unconditioned rows on every idle leaf. The input law
only counts the tag or leaf, without any fresh table. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
open Short2755 Short2755.Primary Short2755.Primary.RootGame
open Windows RateAudit Finset Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.U2754.Digest (Answer)
open Stopped Stopped.Reader Projection
open Uniform2754.Compiler Uniform2754.Compiler.Tape
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] tab frame msg
open _root_.Uniform2752.Reader.Prep
open _root_.Uniform2752.Machine (Replica)
open _root_.Uniform2752.Machine.Completion (Augmented augment augment_atom jointSample)

private def twoDraws {A B : Type} (p : ProbComp A) (q : ProbComp B) : ProbComp (A × B) :=
  p >>= fun a => q >>= fun b => pure (a,b)

private theorem two_atoms {A B : Type} [DecidableEq A] [DecidableEq B]
    (p : ProbComp A) (q : ProbComp B) (a : A) (b : B) :
    Pr[= (a,b) | twoDraws p q] = Pr[= a | p] * Pr[= b | q] := by
  rw [twoDraws, probOutput_bind_eq_tsum, tsum_eq_single a]
  · rw [probOutput_bind_eq_tsum, tsum_eq_single b]
    · simp [probOutput_pure]
    · intro v hv
      simp [probOutput_pure, Ne.symm hv]
  · intro u hu
    simp [Ne.symm hu]

namespace BranchDraw
variable {K Z I J : Type} [Fintype Z] [DecidableEq K]
    (leaf : Leaves K Z) (eligible : K → Prop) (dec : Z → BitVec 256 → Option Answer)

abbrev Choice := (leaf.drawn eligible dec).B ⊕ Z

abbrev Extra : Choice leaf eligible dec → Type
  | .inl _ => Starts × DigTab
  | .inr _ => Starts × Rows

def law : ∀ t : Choice leaf eligible dec, ProbComp (Extra leaf eligible dec t)
  | .inl b => twoDraws (Counter92.uniform Starts) (ST (dec b.val.1))
  | .inr _ => twoDraws (Counter92.uniform Starts) (Counter92.uniform Rows)

def pack : ∀ t : Choice leaf eligible dec, Extra leaf eligible dec t → Branches leaf eligible dec
  | .inl b, v => .inl (b,v)
  | .inr z, v => .inr (z,v)

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (L : I × J → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (which : ∀ i j, L (i,j) → Choice leaf eligible dec)
    (r : ∀ t, Replica (law leaf eligible dec t))

def draw := augment L which r (pack leaf eligible dec)

theorem live_draw
    (freq : ∀ b, Pr[= Sum.inl b | jointSample L which] =
      ENNReal.ofReal ((leaf.drawn eligible dec).w b : ℝ)) :
    LiveCount leaf eligible dec (jointSample (Augmented L r)
      (draw leaf eligible dec L which r)) := by
  intro b i H
  unfold draw
  rw [augment_atom L which r _ _ (.inl b) (i,H), freq]
  · exact congrArg (fun v => ENNReal.ofReal ((leaf.drawn eligible dec).w b : ℝ) * v)
      (two_atoms (Counter92.uniform Starts) (ST (dec b.val.1)) i H)
  · rintro (c|z) a he
    · exact congrArg Sum.inl (Prod.mk.inj (Sum.inl.inj he)).1
    · cases he
  · intro a
    simp [pack]

theorem idle_draw
    (freq : ∀ z, Pr[= Sum.inr z | jointSample L which] =
      if ¬eligible (leaf.key z) then ENNReal.ofReal (leaf.p z : ℝ) else 0) :
    IdleCount leaf eligible dec (jointSample (Augmented L r)
      (draw leaf eligible dec L which r)) := by
  intro z i h
  unfold draw
  rw [augment_atom L which r _ _ (.inr z) (i,h), freq, ite_mul, zero_mul]
  · rw [show law leaf eligible dec (.inr z) =
      twoDraws (Counter92.uniform Starts) (Counter92.uniform Rows) from rfl]
    rw [two_atoms]
  · rintro (c|y) a he
    · cases he
    · exact congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj he)).1
  · intro a
    simp [pack]

end BranchDraw
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
