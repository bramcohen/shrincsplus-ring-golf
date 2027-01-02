import Uniform2754HighSourceJointCalculation
import Uniform2754HighSourceExchange
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
section
open Finset
def order (g : Fin 6) : Fin 3 → Fin 3 :=
  ![![0,1,2],![0,2,1],![1,0,2],![1,2,0],![2,0,1],![2,1,0]] g

def back (g : Fin 6) : Fin 6 := ![0,1,2,4,3,5] g

def shuffle (g : Fin 6) : Equiv.Perm (Fin 3) where
  toFun := order g
  invFun := order (back g)
  left_inv := (by decide : ∀ h : Fin 6,∀ i : Fin 3,order (back h) (order h i)=i) g
  right_inv := (by decide : ∀ h : Fin 6,∀ i : Fin 3,order h (order (back h) i)=i) g

def band (e : Weights) (u : Fin 3) :=
  if u.val<e.1 then 0 else if u.val<e.1+e.2.1 then 1 else
    if u.val<e.1+e.2.1+e.2.2 then 2 else 3

def orbit (e : Weights) (g : Fin 6) := univ.filter fun h : Fin 6 =>
  ∀ i : Fin 3,band e (order (back g) i)=band e (order (back h) i)

def used (e : Weights) := e.1+e.2.1+e.2.2
def copies (e : Weights) :=
  e.1.factorial*e.2.1.factorial*e.2.2.factorial*(3-used e).factorial

theorem copiesPos (e : Weights) : 0<copies e := by
  unfold copies
  positivity

theorem orbitSize : ∀ e ∈ Joint.terms,∀ g : Fin 6,(orbit e g).card=copies e := by
  decide +kernel

theorem copiesScale : ∀ e ∈ Joint.terms,
    used e≤3 ∧ copies e * scale e.1 e.2.1 e.2.2 = 6 * 2048^(3-used e) := by
  decide +kernel
#print axioms orbitSize
#print axioms copiesScale
end

open Finset Contacts Batch Seat
variable {s : Shape} {f : FrameOf} {k : Fin 3} {t : ℕ} (P : Prefix s f k t)
    (U : Fin 3 → Plan t) (T : (Fin 3 → Option Trace) → Prop)

def realSeat : Fin 3 → Seat := ![.A,.B,.C]
def booked (g : Fin 6) (x : Bucket 3) :=
  (∀ i,atStop P (realSeat (order g i)) (U i).stop (x (order g i))) ∧
  T (fun i => shown k (U i) (x (order g i)))

def bookedFee (g : Fin 6) := probability (booked P U T g)
def byOrder (g : Fin 6) := scaled P U T (realSeat (order g 0)) (realSeat (order g 1)) (realSeat (order g 2))

theorem actualSeats : sumSeats P U T = ∑ g,byOrder P U T g := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,←add_assoc]
  rfl

theorem actualOrder (g : Fin 6) :
    byOrder P U T g = (∏ i,aux (U i).stop) * bookedFee P U T g := by
  let v := fun i => realSeat (order g i)
  have e : ![v 0,v 1,v 2] = v := by funext i;fin_cases i <;> rfl
  change scaled P U T (v 0) (v 1) (v 2) = _
  unfold scaled bookedFee probability avg
  simp only [e]
  rw [←Equiv.sum_comp (shiftBucket (shuffle g))]
  rfl
#print axioms actualSeats
#print axioms actualOrder
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
