import Uniform2752ReaderSelectorDraw

/-! Realize both observation counts from a single leaf histogram.
Each extension preserves every source marginal indexed by the key. -/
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

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (L : I × J → Type) [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)]
    (loc : ∀ i j, L (i,j) → Z) (r : ∀ z, Replica (SF (dec z)))
    (s : ∀ t, Replica (law leaf eligible dec t))

abbrev Population := Augmented (Augmented L r) s

def observation := draw leaf eligible dec (Augmented L r) (pick leaf eligible dec L loc r) s

theorem counts (freq : ∀ z, Pr[= z | jointSample L loc] = ENNReal.ofReal (leaf.p z : ℝ)) :
    let q := jointSample (Population leaf eligible dec L r s) (observation leaf eligible dec L loc r s)
    LiveCount leaf eligible dec q ∧ IdleCount leaf eligible dec q :=
  ⟨live_draw leaf eligible dec _ (pick leaf eligible dec L loc r) s
    (pick_live leaf eligible dec L loc r freq),
   idle_draw leaf eligible dec _ (pick leaf eligible dec L loc r) s
    (pick_idle leaf eligible dec L loc r freq)⟩

def fromLeaf : Branches leaf eligible dec → Z
  | .inl v => v.1.val.1
  | .inr v => v.1

omit [Fintype I] [Nonempty I] [Fintype J] [Nonempty J] [∀ i, Fintype (L i)] [∀ i, Nonempty (L i)] in
theorem observation_leaf (i : I) (j : J) (c : Population leaf eligible dec L r s (i,j)) :
    fromLeaf leaf eligible dec (observation leaf eligible dec L loc r s i j c) = loc i j c.1.1 := by
  have eq (t : Choice leaf eligible dec) (v : Extra leaf eligible dec t) :
      fromLeaf leaf eligible dec (pack leaf eligible dec t v) = origin leaf eligible dec t := by
    cases t <;> rfl
  unfold observation draw pick augment
  dsimp only
  rw [eq, origin_route]

end BranchDraw
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754.Fresh
