import Uniform2752MarkedExits

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section

variable {q : ℕ}

def peak (k : Fin 3) (a : Bucket q) (r : Ticket) (survivors : Fin 9 → ℕ) : ℕ :=
  univ.sup fun b => adjusted k a r b (survivors b)

theorem peak_bracket (k : Fin 3) (a : Bucket q) (r : Ticket)
    (sweep extra : Bool) (h : if sweep then sweepAllowed (physical k q) a r
                              else allowed (physical k q) a r)
    (survivors : Fin 9 → ℕ) :
    ∃! e, e ∈ endpoints sweep extra ∧
      bracket (endpoints sweep extra) (peak k a r survivors) e := by
  apply unique_bracket
  refine ⟨if sweep then 29 else 33,?_,?_⟩
  · exact mem_union_left _ (by simp)
  · exact Finset.sup_le_iff.mpr (fun b _ => adjusted_bound k a r sweep h b (survivors b))

theorem peak_le (k : Fin 3) (a : Bucket q) (r : Ticket) (survivors : Fin 9 → ℕ) (e : ℕ) :
    peak k a r survivors ≤ e ↔ ∀ b, adjusted k a r b (survivors b) ≤ e := by
  simp only [peak,Finset.sup_le_iff,mem_univ,true_implies]

#print axioms peak_bracket
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
