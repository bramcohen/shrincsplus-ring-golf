import RetainReverseFront2752
import RetainFactored2752
import RetainOverlap2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
open RetainPacked2752 RetainPacked2752.Products
set_option autoImplicit false

def reverseNum (D a on L masks : ℕ) (B : Tickets) (P T : Prices) :=
  dots L (reverseColumn D a on L masks B P T)

theorem reverseNum_eq : reverseNum = tariffNum := by
  funext D a on L masks B P T
  rw [reverseNum, reverseColumn_eq, tariffNum]

def intervalTickets (q : ℕ) (T : RetainPacked2752.Tables) (d : Fin 4) (m r b s p D : ℕ) : Tickets :=
  fun v i y => RetainPacked2752.Overlap.clipped q D y i (T.front d m r b)
    (fun big => T.rear r (RetainPacked2752.late (RetainPacked2752.limitAt q s p) v) v big i)

theorem intervalTickets_eq : intervalTickets = ticketsAt := by
  funext q T d m r b s p D v i y
  exact RetainPacked2752.Overlap.clipped_eq q D y i (T.front d m r b)
    (fun big => T.rear r (RetainPacked2752.late (RetainPacked2752.limitAt q s p) v) v big i)

def reverseFee (q : Nat) (ledger : List (List Nat)) (T : RetainPacked2752.Tables) : RetainPacked2752.Tariff :=
  fun d m r b s p y h D =>
    if s+b ≤ q ∧ p+D ≤ b ∧ q-b+p ≤ h ∧ h+D ≤ q then
      tariffCeil q D (reverseNum D (q-b-s) (s+p) (b-p-D) 16
        (intervalTickets q T d m r b s p D) (ranksAt T s p y) (RetainPacked2752.basePrice ledger) (h-(q-b+p)))
    else priceTables q ledger T d m r b s p y h D

theorem reverseFee_eq : reverseFee = factored := by
  funext q ledger T d m r b s p y h D
  simp only [reverseFee, reverseNum_eq, intervalTickets_eq, factored]

end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.WalkDots
