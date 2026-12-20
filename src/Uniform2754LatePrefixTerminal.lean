import Uniform2754LatePrefixTariff
import Uniform2754LatePrefixLabel
import Uniform2754LatePrefixDecodedCost

/-! At the last date the actual fee is covered by the unwaived lane
fees and the accrued rank product. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
open Contacts Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


namespace Prefix
variable {y : Fin n → Ticket} {tr : Trace n j} {t : ℕ} {s : State}
variable {μ : Fin n → ℕ} {p : ℚ} {i : Fin n}

open RankMask Batch Return.OrbitBill

theorem terminal_price (lo : 12 ≤ j) (P : Profile) {D : Finset (Fin n)}
    (z : Core k x y tr (j+1) s μ p) (flags : Recorded k x y tr (j+1) s)
    (disc : Discounts k x y tr (j+1) D) (pos : 0 < tariff k P tr x y) :
    tariff k P tr x y ≤ (p * ∏ i, (owed k x y tr (j+1) D i : ℚ)) *
      terminal (rowFor k n j) P.recent P.high P.mid s := by
  obtain ⟨legal,label,price⟩ := tariff_pos pos
  have ok : compatible (rowFor k n j) s P.recent P.high P.mid = true := by
    rw [←label,decoded_label legal]
    exact final_compatible legal lo z flags
  rw [price,terminal,if_pos ok,mul_one,mul_comm p]
  have hs : 0 ≤ (calendar k x y tr).tests.cost :=
    prod_nonneg fun b _ => (piece_bounds _ b).1
  exact mul_le_mul (decoded_cost legal disc) ((accrued_final _ _).trans z.rank.cost)
    hs (prod_nonneg fun i _ => Nat.cast_nonneg _)

#print axioms terminal_price
end Prefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive
