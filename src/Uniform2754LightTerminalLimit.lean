import Uniform2754LightDotSlices
import Uniform2754LightTicketBudget

/-! UNTESTED. The largest admissible digit is the minimum of three
integer quotients. Checking its source inequality loses no solutions. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Paired Reuse
noncomputable section
namespace TicketInputs

def allowance (A : TicketInputs) (q : ℕ) (h : Bool) (w : Window) (i : Fin 3) : ℕ :=
  4000 * 2^144 * P q (A.menus i 0) h true w / H q

def limit (A : TicketInputs) (q : ℕ) (h : Bool) (w : Window) : ℕ :=
  let f := A.allowance q h w
  min (f 0) (min (f 1) (f 2))

theorem price_iff (A : TicketInputs) (q : ℕ) (Z : Bool → Window → ℕ) :
    (∀ i, TerminalPrice q (A.menus i 0) Z) ↔
      ∀ h w, domain q w → Z h w ≤ A.limit q h w := by
  have pos : 0 < H q := by unfold H S; positivity
  constructor
  · intro prices h w hw
    have fit (i : Fin 3) : Z h w ≤ A.allowance q h w i :=
      (Nat.le_div_iff_mul_le pos).2 (prices i h w hw)
    exact le_min (fit 0) (le_min (fit 1) (fit 2))
  · intro fits i h w hw
    apply (Nat.le_div_iff_mul_le pos).1
    have bd := fits h w hw
    simp only [limit, le_min_iff] at bd
    fin_cases i
    · exact bd.1
    · exact bd.2.1
    · exact bd.2.2

theorem valid_limit_iff (A : TicketInputs) (t : Fin 28) (cuts : Thresholds) :
    (∃ Z, A.Valid t cuts Z) ↔ A.Valid t cuts (A.limit (t.val+1)) := by
  constructor
  · rintro ⟨Z, ok⟩
    refine ⟨ok.first, ?_, (A.price_iff _ _).2 (fun _ _ _ => le_rfl),
      ok.step, ok.prefixes, ok.saved, ok.flight, ok.fits⟩
    intro i h w hw
    exact (ok.terminal i h w hw).trans
      (Nat.mul_le_mul_right _ ((A.price_iff _ Z).1 ok.price h w hw))
  · exact fun ok => ⟨_, ok⟩

/-- Share the source across widths and compare before division. -/
def terminalWindow (q : ℕ) (r : Fin 3 → ℕ → Menu) (Z : Bool → Window → ℕ)
    (h : Bool) (w : Window) : Bool :=
  let price := fun i => P q (r i 0) h true w
  decide (Z h w * H q ≤ 4000 * 2^144 * min (price 0) (min (price 1) (price 2)))

theorem terminal_of_windows (q : ℕ) (r : Fin 3 → ℕ → Menu) (Z : Bool → Window → ℕ)
    (checks : ∀ h, ∀ k ≤ q, windowSlice q k (terminalWindow q r Z h) = true) :
    ∀ i, TerminalPrice q (r i 0) Z := by
  intro i h w hw
  have check := windowSlice_sound (checks h) w hw
  simp only [terminalWindow, decide_eq_true_eq] at check
  refine check.trans (Nat.mul_le_mul_left _ ?_)
  fin_cases i
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

#print axioms terminal_of_windows
#print axioms price_iff
#print axioms valid_limit_iff
end TicketInputs
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
