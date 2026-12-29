import Uniform2752ReaderDrawCounts

/-! An eligible point cannot be assigned to the idle branch.
This deduction uses positivity of individual local indices and
therefore does not assume that every formal selector has support. -/
namespace Uniform2752.Machine.Completion
open ShrincsGolfCandidate.CodeW Finset OracleComp OracleComp.EvalDist
open scoped ENNReal Classical
noncomputable section
set_option autoImplicit false

private theorem pos_mean {A : Type} [Fintype A] (f : A → ℚ)
    (nn : ∀ a, 0 ≤ f a) (x : A) (hx : 0 < f x) : 0 < umean A f := by
  let _ : Nonempty A := ⟨x⟩
  exact div_pos (sum_pos' (fun a _ => nn a) ⟨x,mem_univ _,hx⟩) (by positivity)

theorem joint_pos {I J A : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    [DecidableEq A] (L : I × J → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (x : ∀ i j, L (i,j) → A) (i : I) (j : J) (c : L (i,j)) :
    0 < Pr[= x i j c | jointSample L x] := by
  rw [joint_atom_law, ENNReal.ofReal_pos, Rat.cast_pos]
  refine pos_mean _ (fun _ => umean_nonneg fun _ =>
    umean_nonneg fun _ => by split <;> simp) j ?_
  unfold massAt
  refine pos_mean _ (fun _ => umean_nonneg fun _ => by split <;> simp) i ?_
  exact pos_mean _ (fun _ => by split <;> simp) c (by simp)

end
end Uniform2752.Machine.Completion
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
open _root_.Uniform2752.Machine.Completion (Augmented augment augment_places Places jointSample)
open ShrincsGolfCandidate.Bgs4.Ext2899.R97

namespace BranchDraw
variable {K Z I J : Type} [Fintype Z] [DecidableEq K]
    (leaf : Leaves K Z) (eligible : K → Prop) (dec : Z → BitVec 256 → Option Answer)

open _root_.Uniform2752.Machine.Completion (joint_pos)

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (L : I × J → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (branch : ∀ i j, L (i,j) → Branches leaf eligible dec)

theorem present (idle : IdleCount leaf eligible dec (jointSample L branch))
    (i : I) (j : J) (c : L (i,j))
    (good : eligible (leaf.key (fromLeaf leaf eligible dec (branch i j c)))) :
    ∃ b v, branch i j c = Sum.inl (b,v) := by
  have pos := joint_pos L branch i j c
  rcases h : branch i j c with ⟨b,v⟩ | ⟨z,r,H⟩
  · exact ⟨b,v,rfl⟩
  · rw [h] at good pos
    change eligible (leaf.key z) at good
    rw [idle, if_neg (not_not.mpr good)] at pos
    exact False.elim (lt_irrefl _ pos)

end BranchDraw
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
