import HeavyGuardPower2752
import Alias29ContactsKeys

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower
open Words

open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks

abbrev Outside := ↥shifts × Column

def inner (y a : Column) := Contacts.Masks.supplies (realize 0 a) (realize 0 y)

def outer (y : Column) (a : Outside) :=
  Contacts.Masks.supplies (realize a.1.val a.2) (realize 0 y)

def endpoints {c n : ℕ} (x : Site) (v : (Fin c → Column) × (Fin n → Outside)) :
    Fin c ⊕ Fin n → End :=
  Sum.elim (fun i => realize x (v.1 i)) (fun j => realize (x+(v.2 j).1.val) (v.2 j).2)

theorem shift (x d : Site) (u y : Column) (i : Fin 4) :
    Contacts.Masks.supplies (realize (x+d) u) (realize x y) i ↔
      Contacts.Masks.supplies (realize d u) (realize 0 y) i := by
  have e := suppliesAdd x (realize d u) (realize 0 y) i
  rw [show liftBy x (realize 0 y) = realize x y by simp [liftBy,realize]] at e
  exact e

theorem guard_iff {c n : ℕ} (x : Site) (y : Column)
    (v : (Fin c → Column) × (Fin n → Outside)) :
    Guard (endpoints x v) (realize x y) ↔ covers (inner y) (outer y) v := by
  have home (a : Column) (i : Fin 4) :
      Contacts.Masks.supplies (realize x a) (realize x y) i ↔ inner y a i := by
    simpa only [add_zero,inner] using shift x 0 a y i
  rw [Contacts.Masks.splitGuard,covers]
  simp only [Sum.exists,endpoints,Sum.elim_inl,Sum.elim_inr,home,shift,outer]

def allCounts (c n : ℕ) := ∑ y : Column, count (inner y) (outer y) c n

theorem all_eq (x : Site) (c n : ℕ) :
    allCounts c n = ∑ y : Column,
      (univ.filter fun v : (Fin c → Column) × (Fin n → Outside) =>
        Guard (endpoints x v) (realize x y)).card := by
  simp only [allCounts,count_eq,guard_iff]

theorem outside_card : Fintype.card Outside = 6*1020 := by
  rw [Fintype.card_prod,cardColumn,Fintype.card_coe]
  have h : shifts.card = 6 := by decide +kernel
  rw [h]

#print axioms shift
#print axioms guard_iff
#print axioms all_eq
#print axioms outside_card
end GuardPower
end
end Uniform2752.Heavy.Middle
