import Uniform2754OrdinaryHistoryProbeOwnerRaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired

open Pool Pool.BidRow
variable {N X I : Type} {p : X → Path} {w : Path} {q : Vector11} {n : ℕ}

open Signed Reentry.Uniform2754.HighSource.Rolling

def pulse0 (n : ℕ) : ℚ := if n=0 then 1 else 0

theorem pulseMix (L : List (ℚ × ℚ)) (i : ℕ) :
    mix L pulse0 i = if i=0 then (L.map Prod.fst).prod else 0 := by
  induction L generalizing i with
  | nil => simp [mix,pulse0]
  | cons a L ih =>
    rw [mix,ih,ih]
    by_cases h : i=0 <;> simp [h]

theorem restCap (L : List (BidRow I p w q)) :
    0 ≤ (L.map BidRow.M).prod ∧
    (L.map BidRow.M).prod ≤ ((receiptRest L).map Prod.fst).prod := by
  induction L with
  | nil => simp [receiptRest]
  | cons a L ih =>
    rw [receiptRest,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    have p := rowLow a
    exact ⟨mul_nonneg p ih.1,mul_le_mul (le_max_left _ _) ih.2 ih.1 (p.trans (le_max_left _ _))⟩

theorem headCap (a : BidRow I p w q) (L : List (BidRow I p w q)) :
    ((a::L).map BidRow.M).prod ≤ mix (receipt a L) pulse0 0 := by
  rw [pulseMix,if_pos rfl,receipt,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
  exact mul_le_mul (le_max_left _ _) (restCap L).2 (restCap L).1
    ((rowLow a).trans (le_max_left _ _))

def rateTable (c : ℕ) := if 6 ≤ c then pulse0 else positiveParts 0 (RimArithmetic.transfer c)

theorem rateLow (c i : ℕ) : 0 ≤ rateTable c i := by
  rw [rateTable]
  split
  · unfold pulse0;split <;> norm_num
  exact le_max_left _ _

variable [Fintype N] [DecidableEq N]
theorem flat (v : Vector11 → ℚ)
    (tot : ∑ j,v j=1) (low : ∀ j,0 ≤ v j)
    (left : ∀ j a,v (Function.update j 9 a)=v j)
    (right : ∀ j a,v (Function.update j 10 a)=v j)
    (C : N → Center.Row p w) (a : Fin (n+1) → BidRow I p w q)
    (size : Fintype.card N + (n+1) ≤ 78) :
    direct v C a ≤ (∏ i,(C i).M) *
      Signed.mix (receipt (a 0) (List.ofFn fun i : Fin n => a i.succ))
        (rateTable (Fintype.card N)) 0 := by
  rw [rateTable]
  split
  · refine (raw v tot low C a).trans (mul_le_mul_of_nonneg_left ?_
      ((Nat.cast_nonneg _).trans (centersPaid C)))
    rw [List.ofFn_succ]
    exact headCap _ _
  exact expanded v tot low left right C a size

#print axioms flat
end Seam.PhysicalSum
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
