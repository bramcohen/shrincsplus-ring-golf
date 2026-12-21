import Uniform2754IncompleteD1SliceAnchor
import Uniform2754IncompleteD1SingleProfile

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
namespace Prefix
namespace LoadFamily

open _root_.Uniform2754.D1.Fresh (singleCap classPairs)
set_option Elab.async false

theorem slicedSingle {r : Row} {w b prices : ℕ} (hq : r.lanes = 28)
    (hu : r.width = 16 ∨ r.width = 32 ∨ r.width = 64)
    (short : r.last ≤ 27) (last : 4 ≤ r.last) (data : ℕ → ℕ)
    (ok : ∀ c ≤ 28, sliceOK r w b c (data c) = true)
    (table : ∀ c : Fin 29, ∀ h : Fin 4,
      slicedPrice r data (c.val,h.val) = singleCap prices (c.val,h.val))
    {q : ℕ} (le : q ≤ 28) (z : ℕ × ℕ) (hz : z ∈ classPairs q) :
    anchorCost rankPrice r z ≤ (singleCap prices z : ℚ) / 2^256 := by
  obtain ⟨hc,hh⟩ := mem_product.mp (mem_filter.mp hz).1
  have c := mem_range.mp hc
  have eq : slicedPrice r data z = singleCap prices z :=
    table ⟨z.1,by omega⟩ ⟨z.2,mem_range.mp hh⟩
  rw [←eq]
  exact slicedChecked hq.le hu short last data (fun i hi => ok i (hi.trans hq.le)) z

#print axioms slicedSingle
end LoadFamily
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
