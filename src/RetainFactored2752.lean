import RetainTariff2752
import RetainTables2752

namespace RetainPacked2752.Products
set_option autoImplicit false

def ticketsAt (q : Nat) (T : Tables) (d : Fin 4) (m r b s p D : Nat) : Tickets :=
  fun v i y => menu q D y i (T.front d m r b)
    (fun big => T.rear r (late (limitAt q s p) v) v big i)

def ranksAt (T : Tables) (s p y : Nat) : Prices :=
  fun v j => T.rank s p y j v

def factored (q : Nat) (ledger : List (List Nat)) (T : Tables) : Tariff :=
  fun d m r b s p y h D =>
    if s+b ≤ q ∧ p+D ≤ b ∧ q-b+p ≤ h ∧ h+D ≤ q then
      tariffCeil q D (tariffNum D (q-b-s) (s+p) (b-p-D) 16
        (ticketsAt q T d m r b s p D) (ranksAt T s p y) (basePrice ledger) (h-(q-b+p)))
    else priceTables q ledger T d m r b s p y h D

end RetainPacked2752.Products
