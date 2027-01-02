import ReaderMeasureReadback2752
import ReaderMeasureSupport2752
import ReaderMeasureLive2752

/-! Only the original run determines which coordinates to retain.
See ReaderMeasureSpace2752, One-sided support test. -/
namespace Uniform2752.Reader.Prep.Measure
open ShrincsGolf RiscvZkvm.Rv64 Alias29.Shortage Alias29.U2754.Images
open Short2755.Primary.RootGame.FitsCert
open Uniform2752.Reuse.Mask
open Uniform2752.Reuse.Mask.LogRows
open Uniform2752.CountScreen (newCT)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 550
attribute [local irreducible] unpackCoefficients layoutDeep

variable {D : Finset Query} (hb : Bank.book ⊆ D) (C : Calls D)
    (R : MachineState → ℕ → Prop) (entry : P → Fin (newCT 0) → MachineState)

def Owner.observed (p : P) (s : MachineState) (K : D → Prop) (x : D → Ans) :=
  let b := (layoutDeep D).leaf.block p
  let h := Owner.extend (D := D) p (fun j => x (b j))
  ∀ i, Owner.Live R h s i → ∀ j, (b j).val ∈ Owner.reads h s i → K (b j)

structure Kept (K : D → Prop) (x : D → Ans) : Prop where
  endpoints : ∀ l n, l < 4 → ∀ i j, K (endpoint hb l n i j)
  ht3 : (C.ht3 (tau hb 3 0 x)).Kept (fun j => j.val) K x
  ht2 : ∀ a, (top hb C).kept hb C.ht2 a K x
  ht1 : ∀ a, (suffix hb C).kept hb C.ht1 a K x
  ht0 : ∀ a, (branch hb C).kept hb C.ht0 a K x
  letters : ∀ p, clearAt hb C p x → Owner.observed R p (entry p (ownerCarry hb C p x)) K x

theorem Kept.replace {K : D → Prop} {x y : D → Ans} (kept : Kept hb C R entry K x)
    (same : ∀ d, K d → x d = y d) :
    Replacement hb (Owner.normalized R entry C) x y := by
  refine ⟨?_,kept.ht3.together same,fun a => (top hb C).of_kept hb C.ht2 a (kept.ht2 a) same,
    fun a => (suffix hb C).of_kept hb C.ht1 a (kept.ht1 a) same,
    fun a => (branch hb C).of_kept hb C.ht0 a (kept.ht0 a) same,?_⟩
  · intro l n hl
    unfold tau
    funext i j
    rw [same _ (kept.endpoints l n hl i j)]
  · intro p on
    apply Owner.first_retained R
    intro i live
    apply Owner.Letters.same
    exact fun j hj => same _ (kept.letters p on i live j hj)

namespace Direct.Routes
variable {coin : Draw} {J V : Type} [Fintype J] {m : Direct D coin J V}
    (r : Routes m) (n : ℕ)

theorem local_rows (ok : ∀ i : m.Index,
    Kept hb C R entry (fun d => (r.link i).send (.inl d) = none) i.1.2.2) :
    LocalRows hb (Owner.normalized R entry C) coin (fullTree D coin) m.book n r.copies := by
  intro b
  exact Kept.replace hb C R entry (y := ((r.projection n).key b).2.2)
    (ok b.1) (fun d h => (r.untouched n b d h).symm)

#print axioms local_rows
end Direct.Routes
#print axioms Kept.replace
end
end Uniform2752.Reader.Prep.Measure
