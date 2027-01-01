import Uniform2752NonceHalfCase
import Uniform2752NoncePhysical

/-! Preserve all ordered labels under quarter tuple erasure and discharge the retained count. See NonceCount2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
set_option exponentiation.threshold 5000


open ShrincsGolf _root_.Alias29.U2754.Images
open Uniform2752.Reader.PM
open Uniform2754.Calls.Wire (Ring)
open Short2755.Primary.RootGame.FitsCert (P)
attribute [local irreducible] Bank.book
open Uniform2754.Calls.Wire (Label widen unary half)
open Physical (packed owners owner_cases)
open MenuRisk (Width)

def Stable (H G : Ring → Word) :=
  ∀ u, (u.row = 0 ∨ u.degree.val < 7) → H u = G u

variable {H G : Ring → Word} (same : Stable H G)
include same

theorem trailStable (p : P) (r : Fin 2) (s : Fin 256) (i : ℕ) (a : Alphabet) :
    eval H (trail p r s i) a = eval G (trail p r s i) a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have e (x : Alphabet) : H (stepPort p r s i x) = G (stepPort p r s i x) :=
      same _ (.inr (show 6-i < 7 by omega))
    change project (H (stepPort p r s i (eval H (trail p r s i) a))) =
      project (G (stepPort p r s i (eval G (trail p r s i) a)))
    rw [ih,e]

theorem labelsStable (p : P) : labels p H = labels p G := by
  funext v o s d i
  unfold labels
  split
  · rename_i h
    have tip (b : Bool) : endValue o H v h i b = endValue o G v h i b :=
      trailStable same _ _ _ _ _
    unfold hValue
    rw [trailStable same,same (pairRead o H v h i) (.inl rfl)]
    unfold pairRead
    rw [tip,tip]
  · exact trailStable same _ _ _ _ _

omit same
namespace Grid
variable {D : Finset Query} {Z B : Type} [Fintype Z] (g : Grid Z B D)

def view (p : P) (t : B × Zeros p × Tab D) (u : Ring) :=
  t.2.2 ⟨ringQuery u,g.inside u⟩

def rep (p : P) (t : B × Zeros p × Tab D) :=
  repeatsAt (labels p (g.view p t))

def keep (p : P) (deep : B → Tab D → Zeros p) (z : Z) :=
  retain (quarter_book g.hb) p deep (g.base z) (g.dest z)

theorem sameView (p : P) (deep : B → Tab D → Zeros p) (z : Z) :
    Stable (g.view p (g.keep p deep z)) (g.word z) := by
  intro u hu
  let zeros := deep (g.base z) (mask (g.dest z))
  let q : ↥D := ⟨ringQuery u,g.inside u⟩
  have away : ¬ ∃ j, tupleCells (quarter_book g.hb) p zeros j = q := by
    rintro ⟨j,hj⟩
    have e : packets p zeros j = u := Physical.ring_inj (congrArg Subtype.val hj)
    rw [← e] at hu
    rcases hu with h|h
    · exact (show (1 : Fin 2) ≠ 0 by decide) h
    · exact (Nat.lt_irrefl 7) h
  change eraseTuple (quarter_book g.hb) p zeros (g.dest z) q = g.dest z q
  exact if_neg away

theorem atKeep (p : P) (deep : B → Tab D → Zeros p) (z : Z) :
    g.rep p (g.keep p deep z) = repeatsAt (labels p (g.word z)) := by
  unfold rep
  rw [labelsStable (g.sameView p deep z)]

theorem countAt (p : P) (deep : B → Tab D → Zeros p) (z : Z)
    (ok : ¬ bad (physicalBook g) z) :
    (∑ v, ind (g.rep p (g.keep p deep z) v)) ≤
      Fintype.card (Tuple p) * (119808 * Short2755.Windows.floorQ : ℚ) := by
  rw [g.atKeep]
  exact allComparisons g z ok p

#print axioms trailStable
#print axioms labelsStable
#print axioms sameView
#print axioms atKeep
#print axioms countAt
end Grid
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
