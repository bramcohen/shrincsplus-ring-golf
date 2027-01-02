import Uniform2752NonceOrdered

/-! Expose arbitrary physical port histories on the PM grid. See NonceCount2752.md. -/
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

abbrev Port := Alphabet ↪ Ring
def sep (u v : Port) := ∀ x y, u x ≠ v y
def eval (H : Ring → Word) (l : List Port) (a : Alphabet) :=
  l.foldr (fun s x => project (H (s x))) a

structure Grid (Z B : Type) (D : Finset Query) [Fintype Z] where
  base : Z → B
  dest : Z → Tab D
  hb : Bank.book ⊆ D
  expose : ∀ {J : Type} [Fintype J] (s : J ↪ Ring) (h : ∀ j, ringQuery (s j) ∈ D),
    Flat (fun z => saved s h (base z) (dest z)) (fun z => dest z ∘ ringCells s h)

namespace Grid
variable {D : Finset Query} {Z B J : Type} [Fintype Z] [Fintype J]

def physical [Fintype B] {K W : Type} [Fintype K] [Fintype W]
    {C : B → Type} [∀ b, Fintype (C b)] [∀ b, Nonempty (C b)]
    {R : B → K → Type} [∀ b k, Fintype (R b k)]
    (a : ∀ b k, W ≃ C b × R b k) (F : ∀ b, K → Equiv.Perm (C b))
    (ψ : ∀ b, Tab D ≃ K × C b)
    (sd : B → BitVec 128) (cover : ∀ b i, request (sd b) i ∈ D) (r : B → RawTable)
    (index : Z ≃ B × K × W) (hb : Bank.book ⊆ D) : Grid Z B D where
  base z := (index z).1
  dest := destination a F ψ sd cover r index
  hb := hb
  expose s h := gridFlat a F ψ sd cover r index s h

variable (g : Grid Z B D)
include g in
theorem inside (u : Ring) : ringQuery u ∈ D :=
  g.hb (Bank.included (show (ringQuery u).1 = 0 from rfl))

def word (z : Z) (u : Ring) := g.dest z ⟨ringQuery u,g.inside u⟩
def save (s : J ↪ Ring) (z : Z) := saved s (fun j => g.inside (s j)) (g.base z) (g.dest z)
def read (s : J ↪ Ring) (z : Z) := g.word z ∘ s

theorem flat (s : J ↪ Ring) : Flat (g.save s) (g.read s) :=
  g.expose s (fun j => g.inside (s j))

theorem off (s : J ↪ Ring) (u : Ring) (h : ∀ j, s j ≠ u) {x y : Z}
    (e : g.save s x = g.save s y) : g.word x u = g.word y u := by
  let q : ↥D := ⟨ringQuery u,g.inside u⟩
  have away : ¬ ∃ j, ringCells s (fun j => g.inside (s j)) j = q := by
    rintro ⟨j,hj⟩
    exact h j (Physical.ring_inj (congrArg Subtype.val hj))
  have eq := congrArg (fun t : B × Tab D => t.2 q) e
  simpa only [save,saved,if_neg away] using eq

def port (l : List Port) (d : Port) (i : ℕ) := if h : i < l.length then l[i] else d

def history (l : List Port) (d : Port) (pair : l.Pairwise sep) :
    Backward Z (B × Tab D) l.length where
  proj i := g.save (port l d i)
  read i := g.read (port l d i)
  flat _ _ := g.flat _
  apart := by
    intro i hi j hj x y eq
    funext a
    apply g.off (port l d i) (port l d j a) _ eq
    intro b he
    have hj' := hj.trans hi
    simp only [port,dif_pos hi,dif_pos hj'] at he
    exact List.pairwise_iff_getElem.mp pair j i hj' hi hj a b he.symm

theorem runTake (l : List Port) (d : Port) (pair : l.Pairwise sep) (z : Z)
    (i : ℕ) (hi : i ≤ l.length) (a : Alphabet) :
    (g.history l d pair).run z i a = eval (g.word z) (l.take i) a := by
  induction i generalizing a with
  | zero => simp [Backward.run,eval]
  | succ i ih =>
    have h : i < l.length := hi
    rw [Backward.run,ih h.le,List.take_succ_eq_append_getElem h]
    simp only [eval,List.foldr_append,List.foldr_cons,List.foldr_nil,history,read,
      Function.comp_apply,port,dif_pos h]

#print axioms inside
#print axioms flat
#print axioms off
#print axioms runTake
end Grid
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Count
