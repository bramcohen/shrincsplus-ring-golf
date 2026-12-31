import Uniform2752RetainedSelectionTab206
import Uniform2752RetainedSelectionTab207
import Uniform2752RetainedSelectionTab208
import Uniform2752RetainedSelectionTab209
import Uniform2752RetainedSelectionTab211
import Uniform2752RetainedSelectionTab214
import Uniform2752RetainedSelectionTab217
import Uniform2752RetainedSelectionTab220
import Uniform2752RetainedSelectionTab224
import Uniform2752RetainedSelectionTab225
import Uniform2752RetainedSelectionTab227

/-! The selection table of each date: the coverage of the load-29 wave at
date `s` picks one of the eleven tables. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
open Contacts Contacts.Sieve Contacts.Sieve.Small.FirstBooks
open Uniform2752InteriorBandTariffCheck (TK)
set_option autoImplicit false

namespace SelCheck

theorem coverage_eq : Wave.coverage 29 Wave.cap29 Q29.u Q29.d =
    [206, 206, 206, 206, 206, 206, 206, 206, 206, 206, 206, 206, 206, 206, 206, 206, 206,
     207, 207, 207, 207, 207, 207, 208, 208, 208, 208, 209, 211, 214, 217, 220, 224, 227,
     227, 225] := by
  decide +kernel

def tabOf (s : ℕ) : List (List ℕ × List (ℕ × List ℕ)) :=
  if s ≤ 16 then tab206 else if s ≤ 22 then tab207 else if s ≤ 26 then tab208
  else if s = 27 then tab209 else if s = 28 then tab211 else if s = 29 then tab214
  else if s = 30 then tab217 else if s = 31 then tab220 else if s = 32 then tab224
  else if s ≤ 34 then tab227 else tab225

theorem tabOf_spec (s : ℕ) (hs : s < 36) :
    table (FirstCover.Refresh.termList TK 29 Wave.cap29 Q29.u Q29.d s) = tabOf s ∧
      small (FirstCover.Refresh.termList TK 29 Wave.cap29 Q29.u Q29.d s) = true := by
  unfold FirstCover.Refresh.termList
  rw [coverage_eq]
  interval_cases s
  all_goals first
    | exact ⟨table206, small206⟩ | exact ⟨table207, small207⟩ | exact ⟨table208, small208⟩
    | exact ⟨table209, small209⟩ | exact ⟨table211, small211⟩ | exact ⟨table214, small214⟩
    | exact ⟨table217, small217⟩ | exact ⟨table220, small220⟩ | exact ⟨table224, small224⟩
    | exact ⟨table225, small225⟩ | exact ⟨table227, small227⟩

/-! Rows of one endpoint: every `(j, b)` with `supported 1 j b` and every date
`j < s < 36`. -/
def rowsOk (e : ℕ) (js : List ℕ) : Bool :=
  js.all fun j => [false, true].all fun b =>
    (b && decide (j < 4)) || (List.range 36).all fun s => !decide (j < s) || rowTab (tabOf s) e j b s

theorem selection_of_rows {e : ℕ} {js : List ℕ} (h : rowsOk e js = true) {j : ℕ} (hj : j ∈ js)
    {b : Bool} (hb : FirstCover.supported 1 j b) {s : ℕ} (hjs : j < s) (hs : s < 36) :
    Selection e j b s := by
  unfold rowsOk at h
  rw [List.all_eq_true] at h
  have h1 := h j hj
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1
  have hb' : (b && decide (j < 4)) = false := by
    unfold FirstCover.supported at hb
    cases b <;> simp_all <;> omega
  have h2 : ((List.range 36).all fun s => !decide (j < s) || rowTab (tabOf s) e j b s) = true := by
    cases b
    · simpa [hb'] using h1.1
    · simpa [hb'] using h1.2
  rw [List.all_eq_true] at h2
  have h3 := h2 s (List.mem_range.mpr hs)
  simp only [hjs, decide_true, Bool.not_true, Bool.false_or] at h3
  obtain ⟨t, sm⟩ := tabOf_spec s hs
  exact selection_of rfl t sm h3

end SelCheck
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
