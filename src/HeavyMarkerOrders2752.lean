import HeavyMarkerObserve2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

namespace MarkerTerms
open Contacts.Sieve.Large Contacts.Sieve.Small FirstCover

open Target.Owners Meeting.Projection GuardPower.Exchange PhysicalRanks
variable {q : ℕ} (l : Timeline) (f : Setting) (b : Fin 11 → Read.Word)

open _root_.Uniform2752.Heavy.Middle.Contact (charge)

structure Listing (q : ℕ) where
  names : Orders l f → Labels l f q
  start : Orders l f → Starts l f

variable (v : Data) (k : Fin 3) (a : Fin q → Tape k) (o : Listing l f q)
  (Q : Rest k q → Prop)

def success (p : Orders l f) (y : History l f) :=
  Compatible l f b k a (o.names p) (o.start p) Q y

theorem orders_le (h : ∀ z, compulsory (f z) ≤ (l z).count.val) :
    (avg fun p => if Q p then (1:ℚ) else 0) ≤
      ∑ p : Orders l f, ∑ y : History l f, if success l f b k a o Q p y then
        charge (plan v k l f) (lengthRead l f b y) else 0 := by
  letI : Nonempty (Orders l f) := ⟨fun _ => Equiv.refl _⟩
  let g := fun p y => if success l f b k a o Q p y then share l f b y else 0
  refine le_trans (b := avg (fun p => (∑ y, g p y) / rankSize l f)) ?_ ?_
  · exact (avgConst (A:=Orders l f) _).symm.le.trans
      (avgMono fun p => order_le l f b k a (o.names p) (o.start p) Q)
  rw [avg,sum_div]
  refine le_of_eq (sum_congr rfl fun p _ => ?_)
  rw [sum_div,sum_div]
  refine sum_congr rfl fun y _ => ?_
  simp only [g,ite_div,zero_div,volume l f b v k h]

def entryCoeff (w : ℚ) (p : Orders l f) (y : History l f) :=
  if success l f b k a o Q p y then w else 0

theorem row_le (h : ∀ z, compulsory (f z) ≤ (l z).count.val) (w : ℚ) (hw : 0 ≤ w) :
    w * (avg fun p => if Q p then (1:ℚ) else 0) ≤
      ∑ p : Orders l f, ∑ y : History l f, entryCoeff l f b k a o Q w p y *
        charge (plan v k l f) (lengthRead l f b y) := by
  refine (mul_le_mul_of_nonneg_left (orders_le l f b v k a o Q h) hw).trans_eq ?_
  simp only [mul_sum,entryCoeff,mul_ite,ite_mul,zero_mul,mul_zero]

end MarkerTerms

#print axioms MarkerTerms.orders_le
#print axioms MarkerTerms.row_le
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
