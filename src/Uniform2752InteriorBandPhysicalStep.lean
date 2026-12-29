import Uniform2752InteriorBandGroupAdvance
import Uniform2752InteriorBandFirstCheck

/-! Physical obligations for one flag at one date. Only the
local mode contributes to the entry fees. A carried change
uses the plain mode and changes the continuation vector. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset Boundary Uniform2752InteriorBandTargets Uniform2752InteriorBandValue
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {X : Type} [Fintype X] {p : Inputs} {b u q : ℕ} {B : BlockIn} {fi : FlagIn}
  {guard : ℕ → ℕ → ℚ} {H : ℕ → ℕ → ℕ → ℚ}

variable {phys : PhysicalRow} {a : ℕ → X → Address} {c : ℕ}
    {mark : X → Prop} {w : X → ℚ} {op : Op} {W : QFlags}

structure PhysicalStep (phys : PhysicalRow) (p : Inputs) (a : ℕ → X → Address)
    (b c : ℕ) (fi : FlagIn) (op : Op) (W : QFlags) (w : X → ℚ) (mark : X → Prop) where
  mode : ℕ
  stored : (mode,op) ∈ (0,fi.plain)::fi.locals
  side : X → Bool
  nn : ∀ x, 0 ≤ w x
  cost : ∀ j m, (sidePair a b side w mark j m).Below (phys b fi.f mode (index b c) j m)
  link : ∀ x, w x ≠ 0 → p.flagsAt (b+1) (a (b+1) x).change = W ∧
    (a (b+1) x).flag = (2*fi.f+(side x).toNat)%8

theorem PhysicalStep.advance (step : PhysicalStep phys p a b c fi op W w mark)
    (fit : EntryFit p.den p.blocks phys) (hb : b < 11)
    (atB : p.blocks[10-b]? = some B) (hf : fi ∈ B.flags)
    {d : ℕ} (src : ChangeSource (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 fi d op W) :
    Advances p a b c w mark (qadvance op W fi.f) :=
  group_advance fit hb atB hf step.stored (src.nonneg (p.state_nonneg _)) c a step.side
    w mark step.nn step.cost step.link

theorem all_advances (fit : EntryFit p.den p.blocks phys) (hb : b < 11)
    (atB : p.blocks[10-b]? = some B) (hf : fi ∈ B.flags) (weights : Change → X → ℚ)
    (steps : ∀ d op W, ChangeSource (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 fi d op W →
      Nonempty (PhysicalStep phys p a b c fi op W (weights (d,qadvance op W fi.f)) mark)) :
    ∀ d ∈ alternatives p b fi, (∀ x, 0 ≤ weights d x) ∧ Advances p a b c (weights d) mark d.2 := by
  rintro ⟨d,v⟩ mem
  obtain ⟨op,W,src,rfl⟩ := source_of_change mem
  obtain ⟨step⟩ := steps d op W src
  exact ⟨step.nn,step.advance fit hb atB hf src⟩

#print axioms all_advances
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
