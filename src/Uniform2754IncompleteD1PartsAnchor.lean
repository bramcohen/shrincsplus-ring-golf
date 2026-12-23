import Uniform2754IncompleteD1PartsValue
import Uniform2754IncompleteD1SingleProfile

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (foldNatSum singleCap classPairs)
set_option Elab.async false

theorem partsChecked {r : Row} {w b : ℕ} (hq : r.lanes ≤ 28)
    (hu : r.width = 16 ∨ r.width = 32 ∨ r.width = 64)
    (short : r.last ≤ 27) (last : 4 ≤ r.last) (data : ℕ → List SlicePart)
    (ok : ∀ c ≤ r.lanes, partsOK r w b c (data c) = true) (z : ℕ × ℕ) :
    anchorCost rankPrice r z ≤ (partsPrice r data z : ℚ) / 2^256 := by
  refine (jumpAnchor hq hu short last z).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [seedEq r w _ (fun c hc => partsFit last (ok c hc)),partsPrice,foldNatSum]
  refine le_trans ?_ (ceilDiv_bound _ (Nat.factorial_pos _))
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [dateValue,seedRows,flatRangeSum,Nat.cast_sum]
  exact sum_le_sum (fun c hc => partsValue last (ok c (Nat.le_of_lt_succ (mem_range.mp hc))) z)

theorem partsSingle {r : Row} {w b prices : ℕ} (hq : r.lanes = 28)
    (hu : r.width = 16 ∨ r.width = 32 ∨ r.width = 64)
    (short : r.last ≤ 27) (last : 4 ≤ r.last) (data : ℕ → List SlicePart)
    (ok : ∀ c ≤ 28, partsOK r w b c (data c) = true)
    (table : ∀ c : Fin 29, ∀ h : Fin 4,
      partsPrice r data (c.val,h.val) = singleCap prices (c.val,h.val))
    {q : ℕ} (le : q ≤ 28) (z : ℕ × ℕ) (hz : z ∈ classPairs q) :
    anchorCost rankPrice r z ≤ (singleCap prices z : ℚ) / 2^256 := by
  obtain ⟨hc,hh⟩ := mem_product.mp (mem_filter.mp hz).1
  have c := mem_range.mp hc
  have eq : partsPrice r data z = singleCap prices z :=
    table ⟨z.1,by omega⟩ ⟨z.2,mem_range.mp hh⟩
  rw [←eq]
  exact partsChecked hq.le hu short last data (fun i hi => ok i (hi.trans hq.le)) z

#print axioms partsSingle
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
