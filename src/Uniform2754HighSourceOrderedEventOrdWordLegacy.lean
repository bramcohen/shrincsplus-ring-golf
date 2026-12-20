import Uniform2754HighSourceOrderedEventOrdWordChoice
import Uniform2754HighSourceOrderedEventOrdRecurChoice
import Uniform2754HighSourceOrderedEventOrdRecurBasic
import Uniform2754HighSourceOrderedEventOrdRecurEnvelope

/-! A common interface for the original two rows and word templates.
Use the checked legacy predicates directly, so callers of the original
tables do not need any new numerical certificate. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.WordRecur.Template
local notation "C" => ZMod 2049
noncomputable section

def standardAt (i : Fin 31) (h : Template) := Input.standardAt i h

def prices (i : Fin 31) : Template → Bool
  | .legacy h => Recur.Input.prices i h
  | .word b c => Input.prices i (.word b c)

def rows (i : Fin 31) : Template → Bool
  | .legacy h => Recur.Input.rows i h
  | .word b c => Input.rows i (.word b c)

theorem legacy_background (i : Fin 31) (h : Bool) (x t z : C) :
    envelope i (.legacy h) x t z = Recur.envelope i h x t z := by
  by_cases hi : i.val = 0 <;>
    simp [hi, envelope, Recur.envelope, Input.env, Recur.Input.env, Input.bg, Recur.Input.bg]

theorem legacy_standard (i : Fin 31) (h : Bool) :
    standardAt i (.legacy h) = Recur.Input.standardAt i h := by rfl

theorem legacy_prices (i : Fin 31) (h : Bool) :
    prices i (.legacy h) = Recur.Input.prices i h := by rfl

theorem legacy_rows (i : Fin 31) (h : Bool) :
    rows i (.legacy h) = Recur.Input.rows i h := by rfl

theorem legacy_forced (i : Fin 31) (h met : Bool) (n : ℕ) (j k : Bool) :
    Input.forced ⟨i,.legacy h,met,n⟩ j k = Recur.Input.forced ⟨i,h,met,n⟩ j k := by rfl

variable (x t : C) (hf : Aligned x t) (p : Anchor.Choice (arcs hf) t) (i : Fin 31)

def HasLayout : Template → Prop
  | .legacy h => ∃ n : ℕ, (n = 0 ∨ 6 ≤ n ∧ n ≤ 9) ∧
      ∃ d : Recur.Input.Layout ⟨i,h,true,n⟩, Recur.Input.Layout.Match (hf := hf) p d
  | .word b c => ∃ n : ℕ, (n = 0 ∨ 6 ≤ n ∧ n ≤ 9) ∧
      ∃ d : Input.Layout ⟨i,.word b c,true,n⟩, Input.Layout.Match (hf := hf) p d

theorem choose_layout (h : Template) : HasLayout x t hf p i h := by
  cases h with
  | legacy h => exact Recur.Input.Layout.choose_layout x t hf p i h
  | word b c => exact Input.Layout.choose_layout x t hf p i (.word b c)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.WordRecur.Template
