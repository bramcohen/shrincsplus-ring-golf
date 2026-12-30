import HeavyColumnTickets2752
import HeavyGuardFixed2752

namespace Uniform2752.Heavy.Middle
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace GuardPower.Exchange


open _root_.Short2755.Primary.RootGame.Alias29
open Contacts PhysicalRanks Reentry
open _root_.Alias29.Digest (Ticket)
set_option maxRecDepth 14000

abbrev Names (c n : ℕ) := Unit ⊕ (Fin c ⊕ Fin n)

def columns (c n : ℕ) :
    Column × (Fin c → Column) × (Fin n → Column) ≃ (Names c n → Column) where
  toFun v := Sum.elim (fun _ => v.1) (Sum.elim v.2.1 v.2.2)
  invFun u := (u (.inl ()),fun i => u (.inr (.inl i)),fun i => u (.inr (.inr i)))
  left_inv _ := rfl
  right_inv u := by
    funext i
    rcases i with _|i
    · rfl
    cases i <;> rfl

variable {c n : ℕ} (x : Site) (d : Fin n → ↥shifts)

def testColumn (u : Names c n → Column) : ℚ :=
  if Guard (endpoints x ((fun i => u (.inr (.inl i))),
      fun i => (d i,u (.inr (.inr i))))) (realize x (u (.inl ()))) then 1 else 0

theorem test_sum : ∑ u, testColumn (c:=c) x d u = (fixed x c d : ℚ) := by
  rw [← Equiv.sum_comp (columns c n),Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type,fixed,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
    testColumn,columns,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr]

theorem test_avg : avg (testColumn (c:=c) x d) =
    (fixed x c d : ℚ) / 1020^(1+c+n) := by
  rw [avg,test_sum,Fintype.card_fun,cardColumn]
  simp only [Names,Fintype.card_sum,Fintype.card_fin,Fintype.card_unit,Nat.cast_pow,
    Nat.cast_ofNat,add_assoc]

#print axioms test_sum
#print axioms test_avg
end GuardPower.Exchange
end
end Uniform2752.Heavy.Middle
