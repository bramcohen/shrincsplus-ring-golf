import RetainSeventh2752
import RetainSmallFees2752

namespace RetainPacked2752.Products
open RetainBatch2752
set_option autoImplicit false

def hybrid (q : Nat) (ledger : List (List Nat)) (T : Tables) : Tariff :=
  fun d m r b s p y h D =>
    if D < 2 then Low.trimmed q ledger T d m r b s p y h D
    else factored q ledger T d m r b s p y h D

theorem hybrid_eq (q : Nat) (ledger : List (List Nat)) (T : Tables)
    (eq : factored q ledger T = priceTables q ledger T) :
    hybrid q ledger T = factored q ledger T := by
  funext d m r b s p y h D
  rw [hybrid, Low.trimmed_eq, eq, ite_self]

def listScore (u q : Nat) (fee : Tariff) (xs ys : Batch Output) :=
  let F := lastPrice u q (lanePrice q fee)
  multiplier u q 7 * value (priceAt (unseen (F true))) xs + value (priceAt (F false)) ys

theorem listScore_eq (s : Config) (ledger : List (List Nat)) (T : Tables)
    (xs ys : Batch Output)
    (eq : factored s.q ledger T = priceTables s.q ledger T)
    (direct : seventh s.q (mass s 6) = xs)
    (ordinary : ∀ F, value F (common s 7) = value F ys) :
    commonScore s ledger T = listScore s.u s.q (hybrid s.q ledger T) xs ys := by
  rw [hybrid_eq _ _ _ eq, ← direct]
  unfold commonScore listScore
  dsimp only
  rw [seventh_eq, ordinary]

end RetainPacked2752.Products
