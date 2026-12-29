import Uniform2752InteriorBandOrdinaryCheck
import Uniform2752InteriorBandMixtureRow

/-! Bounds for the actual first-date mixture with the input
shape and the numerical mixing certificate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
open Finset Boundary Uniform2752InteriorBandTargets Uniform2752InteriorBandValue
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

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

#print axioms first_check
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Bands
