import HeavyRunCredit2752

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

namespace Menus
open Donor Donor.Codes BandSites
variable {X : Type} [Fintype X] [DecidableEq X]
namespace Book
open Contacts.RootElim
variable (B : Book X)

open Target.Owners
namespace Register
variable {Y : Type} {q n : ℕ} (J : Finset Y) (names : Y → Fin n → Fin q)
variable (I : Uniform2752InteriorBandRates.Inputs) (D : X → ℕ) (A R : Finset X)
  (v : Fin n ≃ ↥(A ∪ R))
open NearArc
variable (deny : Fin n → Y → Finset (Fin q))

structure Base : Prop where
  size : I.q = q
  width : 2 ≤ I.u
  live : ∀ i, 1024 < I.u * 2^(B.layout.atSite i).role.date
  cut : ∀ i, D i ≤ I.q
  refused : Log.Deductions J names deny (fun w => D (v w).val)

variable {B J names I D A R v deny}

def Base.zero (base : Base B J names I D A R v deny) :
    Setup B J names I D A R v deny (fun _ _ _ => 0) := by
  refine ⟨base.size,base.width,base.live,base.cut,base.refused,
    fun _ _ _ _ => le_rfl,fun _ _ _ _ _ _ => rfl,?_⟩
  intro w p hp
  rw [sum_const_zero]
  unfold exitLimit Ledger.exitCap
  exact div_nonneg (add_nonneg (by positivity) (cap_nn _ _ _)) (by norm_num)

variable {k : Fin 3} {a : Y → Bucket q} {r : Y → Ticket}
  {central : Fin n → Y → Fin q → ℚ} {mark : Option (Fin n)}

def Base.full (base : Base B J names I D A R v deny)
    (pay : Exits B J names I A R v k a r central (credit B names I A R v mark)) :
    Setup B J names I D A R v deny
      (fun w p i => central w p i + credit B names I A R v mark w p i) :=
  pay.setup base.size base.width base.live base.cut base.refused

theorem Base.central (base : Base B J names I D A R v deny)
    (pay : Exits B J names I A R v k a r central (credit B names I A R v mark))
    (w : Fin n) (p : Y) (hp : p ∈ J) :
    central w p (names p w) ≤ Visits.extra (base.full pay).install (names p) w :=
  (le_add_of_nonneg_right (credit_nn _ _ _ _ _ _ _ _ _ _)).trans
    ((base.full pay).paid w p hp)

theorem Base.near (base : Base B J names I D A R v deny)
    (pay : Exits B J names I A R v k a r central (credit B names I A R v mark))
    (w : Fin n) (p : Y) (hp : p ∈ J)
    (j : Fin n) (hj : mark = some j) (lt : j < w) (eq : names p j = names p w) :
    allowance B I A R v w ≤ Visits.extra (base.full pay).install (names p) w := by
  have e : credit B names I A R v mark w p (names p w) = allowance B I A R v w :=
    if_pos ⟨j,hj,lt,eq⟩
  rw [← e]
  exact (le_add_of_nonneg_left (pay.hc w p hp _)).trans ((base.full pay).paid w p hp)

end Register

end Book
end Menus
end MarkerTerms

#print axioms MarkerTerms.Menus.Book.Register.Base.central
#print axioms MarkerTerms.Menus.Book.Register.Base.near
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
