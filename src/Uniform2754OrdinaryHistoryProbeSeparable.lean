import Uniform2754OrdinaryHistoryProbeRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
def owning : Probe → Fin 11
  | .early i _ | .later i _ => ⟨min (i/4) 10,by omega⟩
  | _ => 0

variable (k : Fin 3) (j : ℕ) (r a : Ticket) (u v : Vector11)
theorem readRank (i : ℕ) (e : u ⟨min (i/4) 10,by omega⟩ = v ⟨min (i/4) 10,by omega⟩) :
    Event.digits (reticket a u) i = Event.digits (reticket a v) i := by
  simp only [Event.digits,reread,Paths.ordinary]
  split
  · rename_i h
    have f : (⟨min (i/4) 10,by omega⟩:Fin 11) = ⟨i/4,h⟩ := by ext;dsimp;omega
    rw [f] at e
    rw [e]
  rfl

theorem sameRoute {a b : Ticket} (h : a.1=b.1) :
    Event.path k a = Event.path k b ∧ solo k a = solo k b := by
  obtain ⟨x,u⟩ := a
  obtain ⟨y,v⟩ := b
  change x=y at h
  subst y
  exact ⟨rfl,rfl⟩

theorem readDirect (i : ℕ) (e : u ⟨min (i/4) 10,by omega⟩ = v ⟨min (i/4) 10,by omega⟩) :
    directBit k r (reticket a u) i ↔ directBit k r (reticket a v) i := by
  have s : solo k (reticket a u) = solo k (reticket a v) := (sameRoute k (a:=reticket a u) (b:=reticket a v) rfl).2
  unfold directBit Direct GoodSend
  rw [s]
  simp only [readRank a u v i e]
  <;> rfl

theorem rankLocal (q : Probe) (e : u (owning q) = v (owning q)) :
    probe k j r (reticket a u) q ↔ probe k j r (reticket a v) q := by
  have s : solo k (reticket a u) = solo k (reticket a v) := (sameRoute k (a:=reticket a u) (b:=reticket a v) rfl).2
  have t : Event.path k (reticket a u) = Event.path k (reticket a v) := (sameRoute k (a:=reticket a u) (b:=reticket a v) rfl).1
  cases q with
  | early i b => rw [probe,probe,readDirect k r a u v i e,t]
  | later i ys => rw [probe,probe,readDirect k r a u v i e,s]
  | last i => simp only [probe,Event.terminal,Event.last,reread,t]
  | cover z => rw [probe,probe,s]

#print axioms rankRefresh
#print axioms rankLocal
end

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
