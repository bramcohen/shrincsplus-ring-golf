import Uniform2754OrdinaryHistoryProbeLocalRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


structure Separable (F : Ticket → ℚ) where
  row : Ticket → (i : Fin 11) → Fin (radix i.val) → ℚ
  split : ∀ a u,F (reticket a u) = ∏ i,row a i (u i)

namespace Separable
variable {F G : Ticket → ℚ} (L : Separable F) (M : Separable G)

def rate (a : Ticket) (i : Fin 11) := avg (L.row a i)
def price (a : Ticket) := ∏ i,L.rate a i

theorem product (a : Ticket) :
    avg (fun u => F (reticket a u)) = L.price a := by
  simp_rw [L.split]
  unfold price rate avg
  rw [prod_div_distrib,Fintype.prod_sum (L.row a)]
  simp only [Vector11,Fintype.card_pi,Nat.cast_prod]

theorem mean : avg F = avg L.price := by
  rw [rankRefresh F]
  exact congrArg avg (funext L.product)

def times : Separable (fun a => F a * G a) where
  row a i z := L.row a i z * M.row a i z
  split a u := by rw [L.split,M.split,prod_mul_distrib]

def constant (m : ℚ) : Separable (fun _ => m) where
  row _ i _ := if i=0 then m else 1
  split _ _ := by simp

def many {I : Type} (s : Finset I) (A : I → Ticket → ℚ) (h : ∀ x,Separable (A x)) :
    Separable (fun a => ∏ x ∈ s,A x a) where
  row a i z := ∏ x ∈ s,(h x).row a i z
  split a u := by
    rw [prod_comm (s:=univ) (t:=s)]
    exact prod_congr rfl (fun x _ => (h x).split a u)

variable (k : Fin 3) (j : ℕ) (r : Ticket)
def literal (q : Probe) (f : Prop → ℚ) : Separable (fun a => f (probe k j r a q)) where
  row a i z := if i=owning q then
    f (probe k j r (reticket a (Function.update (Paths.splitRanks a.2).1 i z)) q) else 1
  split a u := by
    rw [prod_eq_single (owning q)]
    · rw [if_pos rfl]
      exact congrArg f (propext (rankLocal k j r a u _ q (by simp)))
    · intro i _ e
      rw [if_neg e]
    simp

def base (b : Bool) : Separable (emptyFee k j r b) :=
  literal k j r (.early j b) (fun p => if p then 0 else 1)

def discount (q : Probe) (z : ℚ) : Separable (reduced k j r F q z) :=
  L.times (literal k j r q (fun p => if p then z else 1))

#print axioms mean
#print axioms discount
end Separable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
