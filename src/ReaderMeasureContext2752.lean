import ReaderMeasureReadback2752
import ReaderMeasureSplit2752
import ReaderMeasureOwner2752

/-! Local checks on a common context imply the physical mask and key links.
See ReaderMeasureSpace2752. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf RiscvZkvm.Rv64 Alias29.Shortage Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open Uniform2752.Reuse.Mask
open Uniform2752.Reuse.Mask.LogRows
open Uniform2752.CountScreen (newCT)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option exponentiation.threshold 550
attribute [local irreducible] unpackCoefficients layoutDeep

variable {D : Finset Query} (hb : Bank.book ⊆ D) (C : Calls D)
    (R : MachineState → ℕ → Prop) (entry : P → Fin (newCT 0) → MachineState)

structure Examined (x y : D → Ans) : Prop where
  endpoints : ∀ l n, l < 4 → tau hb l n x = tau hb l n y
  ht3 : (C.ht3 (tau hb 3 0 x)).Together (fun j => x j.val) (fun j => y j.val)
  ht2 : ∀ a, (top hb C).compatible hb C.ht2 a x y
  ht1 : ∀ a, (suffix hb C).compatible hb C.ht1 a x y
  ht0 : ∀ a, (branch hb C).compatible hb C.ht0 a x y
  letters : ∀ p, clearAt hb C p x →
    Owner.Fixed (D := D) (p := p) R
      (fun j => x ((layoutDeep D).leaf.block p j))
      (fun j => y ((layoutDeep D).leaf.block p j))
      (entry p (ownerCarry hb C p x))

theorem Examined.replacement {x y : D → Ans} (h : Examined hb C R entry x y) :
    Replacement hb (Owner.normalized R entry C) x y :=
  ⟨h.endpoints,h.ht3,h.ht2,h.ht1,h.ht0,
    fun p on => Owner.exit_eq R entry C (ownerCarry hb C p x) (h.letters p on)⟩

namespace Direct.Routes
variable {coin : Draw} {J V : Type} [Fintype J]
    {m : Direct D coin J V} (r : Routes m) (n : ℕ)

theorem rows (hb : Bank.book ⊆ D) (C : Calls D) (R : MachineState → ℕ → Prop)
    (entry : P → Fin (newCT 0) → MachineState)
    (check : ∀ (i : m.Index) (y : D → Ans),
      (∀ d : D, (r.link i).send (.inl d) = none → y d = i.1.2.2 d) →
      Examined hb C R entry i.1.2.2 y) :
    LocalRows hb (Owner.normalized R entry C) coin (fullTree D coin) m.book n r.copies := by
  intro b
  exact Examined.replacement hb C R entry
    (check b.1 ((r.projection n).key b).2.2 (r.untouched n b))

#print axioms rows
end Direct.Routes

variable (coin : Draw) (tree : RawTable × Unit → coin.I → Block (D → Ans))
    {V : Type} (B : Book (start D coin tree) V) (n : ℕ)
    (a : Split B.space)

theorem context_rows
    (check : ∀ i j : B.space.Fine, (a.coord i).1 = (a.coord j).1 →
      Examined hb C R entry (Root.key coin tree i.1).2.2 (Root.key coin tree j.1).2.2) :
    LocalRows hb (Owner.normalized R entry C) coin tree B n a.copies := by
  intro b
  exact Examined.replacement hb C R entry (check _ _ (a.context n b).symm)

theorem same_key (b : B.space.Leaf n) :
    ((projected coin tree B n a.copies).key b).2.1 = ((B.atIndex b.1).gate
      b.1.2.1 b.2.1).sk :=
  congrArg secret (a.same_column n b)

theorem same_raw
    (raw : ∀ i j : B.space.Fine, (a.coord i).1 = (a.coord j).1 →
      (Root.key coin tree i.1).1 = (Root.key coin tree j.1).1)
    (b : B.space.Leaf n) :
    ((projected coin tree B n a.copies).key b).1 = (Root.key coin tree b.1.1).1 :=
  raw _ _ (a.context n b)

#print axioms Examined.replacement
#print axioms context_rows
#print axioms same_key
#print axioms same_raw
end
end Uniform2752.Reader.Prep.Measure
