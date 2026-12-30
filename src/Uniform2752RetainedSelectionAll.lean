import Uniform2752RetainedSelectionRows1
import Uniform2752RetainedSelectionRows2
import Uniform2752RetainedSelectionRows3
import Uniform2752RetainedSelectionRows4
import Uniform2752RetainedSelectionRows5
import Uniform2752RetainedSelectionRows8
import Uniform2752RetainedSelectionRows13
import Uniform2752RetainedSelectionRows20
import Uniform2752RetainedSelectionRows33

/-! `Selection e j b s` for every endpoint, every supported `(j, b)` with
`j < 36`, and every date `j < s < 36`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
open FirstCover
set_option autoImplicit false

theorem selection_all (e : ℕ) (he : e ∈ MiddleBand.endpoints false (fourth 1 29))
    (j : ℕ) (hj : j < 36) (b : Bool) (hb : supported 1 j b) (s : ℕ) (hjs : j < s) (hs : s < 36) :
    Selection e j b s := by
  have h : e ∈ ({1,2,3,4,5,8,13,20,33} : Finset ℕ) :=
    (show MiddleBand.endpoints false (fourth 1 29) = ({1,2,3,4,5,8,13,20,33} : Finset ℕ)
      by decide +kernel) ▸ he
  have hj' := List.mem_range.mpr hj
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact SelCheck.selection_of_rows SelCheck.rows1 hj' hb hjs hs
  · exact SelCheck.selection_of_rows SelCheck.rows2 hj' hb hjs hs
  · exact SelCheck.selection_of_rows SelCheck.rows3 hj' hb hjs hs
  · exact SelCheck.selection_of_rows SelCheck.rows4 hj' hb hjs hs
  · exact SelCheck.selection_of_rows SelCheck.rows5 hj' hb hjs hs
  · exact SelCheck.selection_of_rows SelCheck.rows8 hj' hb hjs hs
  · exact SelCheck.selection_of_rows SelCheck.rows13 hj' hb hjs hs
  · exact SelCheck.selection_of_rows SelCheck.rows20 hj' hb hjs hs
  · exact SelCheck.selection_of_rows SelCheck.rows33 hj' hb hjs hs

end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Recorded
