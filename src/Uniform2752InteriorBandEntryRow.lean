import Uniform2752InteriorBandPositiveResponse
import Uniform2752InteriorBandScalarRow

/-! Turn the physical comparison at each compressed destination
into both scalar continuation bounds of a rational advance. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset Uniform2752InteriorBandValue Uniform2752InteriorBandTargets Boundary
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

variable {X : Type} [Fintype X] {p : Inputs} {b : ℕ} {B : BlockIn} {fi : FlagIn}

def grouped {H : Finset ℕ} (next : X → H) (side : X → Bool) (s w : X → ℚ) (mark : X → Prop) :
    Step X H :=
  ⟨next,fun x => decide (mark x),side,fun x => w x * s x⟩

def Pair.Below (u v : Pair) := u.left ≤ v.left ∧ u.right ≤ v.right

theorem Fits.weaken {u v : Pair} {a : Allowance} (h : Fits v a) (le : u.Below v) :
    Fits u a :=
  ⟨le.1.trans h.left,le.2.trans h.right,(add_le_add le.1 le.2).trans h.total⟩

theorem entry_row {phys : PhysicalRow} (fit : EntryFit p.den p.blocks phys)
    (hb : b < 11) (atB : p.blocks[10-b]? = some B) (hf : fi ∈ B.flags)
    {mode : ℕ} {op : Op} (stored : (mode,op) ∈ (0,fi.plain)::fi.locals)
    (W : QFlags) (ok : Positive.flags W) (c : ℕ) (H : Finset ℕ)
    (rows : ∀ t ∈ op.getD c [], t.h ∈ H)
    (next : X → H) (side : X → Bool) (s w : X → ℚ) (mark : X → Prop)
    (a : ℕ → X → Address) (w0 : ∀ x, 0 ≤ w x)
    (charged : ∀ j : H, ∀ m, ((grouped next side s w mark).pair j m).Below (phys b fi.f mode c j.val m))
    (follow : ∀ x, w x ≠ 0 → ∀ m,
      continuation p a m (b+1) x ≤ s x * component m
        (readSide (children W fi.f).1 (children W fi.f).2 (next x).val (side x))) :
    ∃ r : Row X X, r.Check w mark (continuation p a false (b+1)) (continuation p a true (b+1))
      ((qat (qadvance op W fi.f) c).1 / p.den) ((qat (qadvance op W fi.f) c).2 / p.den) := by
  have paid (j : H) (m : Bool) :
      Fits ((grouped next side s w mark).pair j m) (fees p.den j.val m (op.getD c [])) := by
    refine Fits.weaken ?_ (charged j m)
    rw [← show 10-(10-b) = b by omega]
    exact fit _ B atB fi hf _ stored c j.val m
  have step := row_check p.den H (children W fi.f).1 (children W fi.f).2 (op.getD c [])
    rows next side s (fun j _ t => children_nonneg ok _ j t)
    w mark (continuation p a false (b+1)) (continuation p a true (b+1)) paid
    (fun x live => follow x live false) (fun x live => follow x live true)
  obtain ⟨full,marked⟩ := Row.local_bound _ w0 step
  rw [advance_at]
  exact scalar_row _ _ _ _ _ _ (continuation_nn _ _ _ _) (continuation_nn _ _ _ _) full marked

#print axioms entry_row
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
