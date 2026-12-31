import HeavyRankOracle2752
import Uniform2754IncompleteD1MaskClose

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace ClosePool

open LoadFamily

structure Prices where
  skip : ℕ
  old : ℕ
  extra : ℕ

def Prices.get (p : Prices) : Check → ℕ
  | .skip => p.skip
  | .old => p.old
  | .leave | .join => p.extra

def Prices.add (p q : Prices) : Prices :=
  ⟨p.skip+q.skip,p.old+q.old,p.extra+q.extra⟩

theorem get_add (p q : Prices) (c : Check) :
    (p.add q).get c = p.get c + q.get c := by
  cases c <;> rfl

def charge (r : Row) (t : ℕ) (s : State) (m : Marks) (c : Check) :=
  let x := m.update s.center (2^(t%4)) c
  LastRank.oracle t (t == r.last) (x.active ++ x.retired)

def fees (r : Row) (t : ℕ) (s : State) (m : Marks) (w : ℕ) : Prices :=
  ⟨w * charge r t s m .skip,w * charge r t s m .old,w * charge r t s m .join⟩

private theorem charge_join_leave (r : Row) (t : ℕ) (s : State) (m : Marks) :
    charge r t s m .join = charge r t s m .leave := by
  have perm : ((2^(t%4) : ℕ) :: (m.active ++ m.retired)).Perm
      (m.active ++ (2^(t%4) :: m.retired)) := List.perm_middle.symm
  have h := markPricePerm perm t (t == r.last)
  rw [← LastRank.oracle_eq] at h
  exact h

private theorem select_fee (r : Row) (t : ℕ) (s : State) (m : Marks) (w : ℕ) (c : Check) :
    (fees r t s m w).get c = w * charge r t s m c := by
  cases c with
  | skip | old | join => rfl
  | leave => exact congrArg (w * ·) (charge_join_leave r t s m)

theorem get_fees (r : Row) (t : ℕ) (s : State) (m : Marks) (w : ℕ) (v : Move) :
    (fees r t s m w).get v.check = w * moveRate r t s v m := by
  have h := moveRateEq r t s v m
  rw [← LastRank.oracle_eq] at h
  exact (select_fee r t s m w v.check).trans (congrArg (w * ·) h.symm)

#print axioms charge_join_leave
#print axioms select_fee
#print axioms get_add
#print axioms get_fees
end ClosePool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
