import Uniform2752NoncePorts

/-! Recover both requested packets from a single union of ranges. See NonceCount2752.md. -/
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

structure Plan where
  now : Bool → Port
  path : Bool → List Port
  depth : ∀ b, (path b).length ≤ 15
  pair : ∀ b, (path b).Pairwise sep
  prior : ∀ b s, s ∈ path b → ∀ c, sep (now c) s

namespace Plan
variable (p : Plan)

def pool := univ.image (p.now false) ∪ univ.image (p.now true)

theorem size : p.pool.card ≤ 2 * Fintype.card Alphabet := by
  rw [two_mul]
  unfold pool
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (card_image_le.trans (le_of_eq card_univ))
    (card_image_le.trans (le_of_eq card_univ))

theorem inside (b : Bool) (x : Alphabet) : p.now b x ∈ p.pool := by
  cases b
  · exact mem_union_left _ (mem_image_of_mem _ (mem_univ x))
  · exact mem_union_right _ (mem_image_of_mem _ (mem_univ x))

def number : ↥p.pool ≃ Fin p.pool.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)

def entry (b : Bool) : Alphabet ↪ Fin p.pool.card where
  toFun x := p.number ⟨p.now b x,p.inside b x⟩
  inj' := fun _ _ e => (p.now b).injective (congrArg Subtype.val (p.number.injective e))

def target : Fin p.pool.card ↪ Ring where
  toFun i := (p.number.symm i).val
  inj' := fun _ _ e => p.number.symm.injective (Subtype.ext e)

theorem targetEntry (b : Bool) (x : Alphabet) : p.target (p.entry b x) = p.now b x := by
  change (p.number.symm (p.number ⟨p.now b x,p.inside b x⟩)).val = _
  rw [Equiv.symm_apply_apply]

variable {D : Finset Query} {Z B : Type} [Fintype Z] (g : Grid Z B D)

def comparison : Comparison Z (B × Tab D) where
  n := p.pool.card
  size := p.size
  k b := (p.path b).length
  depth := p.depth
  path b := g.history (p.path b) (p.now b) (p.pair b)
  entry := p.entry
  proj := g.save p.target
  read := g.read p.target
  flat := g.flat _
  earlier := by
    intro b i hi x y e
    funext a
    change g.word x (Grid.port (p.path b) (p.now b) i a) =
      g.word y (Grid.port (p.path b) (p.now b) i a)
    simp only [Grid.port,dif_pos hi]
    apply g.off p.target _ _ e
    intro j
    have hj : p.target j ∈ p.pool := (p.number.symm j).property
    rcases mem_union.mp hj with h | h
    · obtain ⟨u,_,hu⟩ := mem_image.mp h
      rw [← hu]
      exact p.prior b _ (List.getElem_mem hi) false u a
    · obtain ⟨u,_,hu⟩ := mem_image.mp h
      rw [← hu]
      exact p.prior b _ (List.getElem_mem hi) true u a

def req (H : Ring → Word) (b : Bool) (a : Word) :=
  p.now b (eval H (p.path b) (project a))

theorem requested (z : Z) (b : Bool) (a : Word) :
    p.target ((p.comparison g).inputAt z b a) = p.req (g.word z) b a := by
  change p.target (p.entry b ((g.history (p.path b) (p.now b) (p.pair b)).run z
    (p.path b).length (project a))) = _
  unfold req
  rw [targetEntry,g.runTake _ _ _ _ _ le_rfl,List.take_length]

theorem hit (z : Z) (a b : Word)
    (ne : p.req (g.word z) false a ≠ p.req (g.word z) true b)
    (eq : project (g.word z (p.req (g.word z) false a)) =
      project (g.word z (p.req (g.word z) true b))) :
    (p.comparison g).hit z a b := by
  rw [← p.requested g z false a,← p.requested g z true b] at ne eq
  exact ⟨fun e => ne (congrArg p.target e),eq⟩

#print axioms size
#print axioms inside
#print axioms targetEntry
#print axioms requested
#print axioms hit
end Plan
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
