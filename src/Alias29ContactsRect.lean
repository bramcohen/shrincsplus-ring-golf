import Alias29ContactsReplay
import Alias29ContactsRanks
namespace Short2755.Primary.RootGame.Alias29.FastPairs
open PhysicalRanks
set_option maxHeartbeats 9000000
set_option maxRecDepth 30000

def scan (n : Nat) (f : Nat → Bool) := (List.range n).all f

theorem readScan {n : Nat} {f : Nat → Bool} (e : scan n f = true)
    {i : Nat} (h : i < n) : f i = true :=
  List.all_eq_true.mp e i (List.mem_range.mpr h)

theorem multiplicityEq (i : Key) : multiplicity i.val = weight i := by
  have e : scan 165 (fun j => decide (multiplicity j = weights12[j]?.getD 0)) = true :=
    by decide +kernel
  have a := of_decide_eq_true (readScan e i.isLt)
  rw [List.getElem?_eq_getElem (by rw [length12];exact i.isLt)] at a
  exact a

def atMost (i : Nat) (a b c : Nat) :=
  if aa i ≤ a ∧ bb i ≤ b ∧ cc i ≤ c then multiplicity i else 0

def digit (a b c : Nat) :=
  if a+b ≤ 22 ∧ 22 ≤ a+b+c then multiplicity (14*a+b-(if 154 ≤ 14*a+b then 1 else 0))
  else 0

def box : Nat → Nat → Nat → Nat
  | 0,_,_ => 0
  | _,0,_ => 0
  | i+1,j+1,k => rect i j k

def validBox (a b c : Nat) := decide (box (a+1) (b+1) c + box a b c =
  box a (b+1) c + box (a+1) b c + digit a b c)

theorem checked : scan 12 (fun a => scan 14 (fun b => scan 23 (validBox a b))) = true :=
  by decide +kernel

theorem equation {a b c : Nat} (ha : a ≤ 11) (hb : b ≤ 13) (hc : c ≤ 22) :
    box (a+1) (b+1) c + box a b c =
    box a (b+1) c + box (a+1) b c + digit a b c := by
  exact of_decide_eq_true (readScan (readScan (readScan checked (i:=a) (by omega)) (i:=b) (by omega)) (i:=c) (by omega))

#print axioms equation
#print axioms multiplicityEq
end Short2755.Primary.RootGame.Alias29.FastPairs
