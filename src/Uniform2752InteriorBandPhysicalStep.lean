import Uniform2752InteriorBandOrdinaryCheck
import Uniform2752InteriorBandMixtureRow
import Uniform2752InteriorBandGroupAdvance

namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset Boundary Uniform2752InteriorBandTargets Uniform2752InteriorBandValue
open scoped Classical
noncomputable section
set_option autoImplicit false

set_option maxHeartbeats 1000000

section
variable {X : Type} [Fintype X] {p : Inputs} {b u q : ℕ} {B : BlockIn} {fi : FlagIn}
  {guard : ℕ → ℕ → ℚ} {H : ℕ → ℕ → ℕ → ℚ}

def alternatives (p : Inputs) (b : ℕ) (fi : FlagIn) :=
  changes (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 fi

theorem first_check (h : Ends u q p guard) (fit : MixFit p.front p.blocks H)
    (hb : b < 11) (atB : p.blocks[10-b]? = some B)
    (nd : (B.flags.map FlagIn.f).Nodup) (hf : fi ∈ B.flags) (first : B.first = true)
    {c : ℕ} (hc : c ≤ 28) (a : ℕ → X → Address)
    (rate : ℕ → ℚ) (w : Change → X → ℚ) (f : X → ℚ) (mark : X → Prop)
    (r0 : ∀ d ∈ alternatives p b fi, 0 ≤ rate d.1)
    (w0 : ∀ d ∈ alternatives p b fi, ∀ x, 0 ≤ w d x)
    (cap : ∀ d, rate d ≤ H fi.f (index b c) d)
    (raw : ∀ d ∈ alternatives p b fi, Advances p a b c (w d) mark d.2)
    (up : ∀ x, f x ≤ scale b c * mixture (alternatives p b fi) rate w x) :
    ∃ r : Row X X, r.Check f mark (continuation p a false (b+1)) (continuation p a true (b+1))
      (p.responseAt b 0 fi.f c false) (p.responseAt b 0 fi.f c true) := by
  have mem := List.mem_of_getElem? atB
  have len := h.rows (10-b) B atB first fi hf
  rw [show 10-(10-b) = b by omega] at len
  obtain ⟨r,hrow⟩ := mixture_row p.den p.front (index b c)
    (p.stateAt (b+1)).1 (p.stateAt (b+1)).2 fi (row_lt hc len) rate w mark
    (continuation p a false (b+1)) (continuation p a true (b+1))
    (continuation_nn _ _ _ _) (continuation_nn _ _ _ _) r0 w0
    (fun d => (cap d).trans (fit B mem first fi hf _ d)) raw
  have nn (x : X) : 0 ≤ mixture (alternatives p b fi) rate w x := by
    apply List.sum_nonneg
    intro y hy
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hy
    exact mul_nonneg (w0 d hd x) (r0 d hd)
  rw [Inputs.first_value hb atB nd hf first,Inputs.first_value hb atB nd hf first]
  exact uncompress hrow nn (continuation_nn _ _ _ _) (continuation_nn _ _ _ _)
    (show 0 ≤ scale b c by unfold scale; positivity) f up
end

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

end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
