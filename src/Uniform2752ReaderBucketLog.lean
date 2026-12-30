import Uniform2752ReaderShortCoupling
import CapRowBounds2752

/-! ReaderShortListsLog2752 §3.3. Use the padded root children
from the capped row. Only the side injections into the fresh tape
are needed here. Event coverage is in the separate coupling. -/
namespace Uniform2752.Reuse.Mask.LogRows
open Uniform2752.CapRowBounds
open Finset
noncomputable section
set_option autoImplicit false

def paddedBucket {l n : ℕ} (hl : l < 4) (slot : Fin 2 → (Fin (rowChildCap l) ↪ Fin n)) :
    Bucket l n where
  overflow f := ∃ side : Fin 2, ∃ b : Fin (rowMod l),
    257 ≤ #{t : Fin (rowChildCap l) | label120 (rowMod l) (f (slot side t)) = b.val}
  bound := by
    refine (row_bucket_overflow_le hl slot).trans ?_
    rcases l with _ | _ | _ | _ | l <;> first | omega | norm_num [deltaCap, allowance]

end
end Uniform2752.Reuse.Mask.LogRows
