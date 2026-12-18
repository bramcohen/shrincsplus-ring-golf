import Uniform2754ChainRadiusProofJointCache22
import Uniform2754ChainRadiusProofJointScale22
namespace RadiusMini.Trial
open WarmMini RadiusMini.Card
set_option maxHeartbeats 36000000
set_option maxRecDepth 40000
set_option exponentiation.threshold 320000
def plain (m : Fin 16) (e : Nat) :=
  fold22 14 (2^928) (decide (12<e)) (slots22 m) e
def lookup : Fin 16 → Nat → Nat
  | 0 => bill0
  | 1 => bill1
  | 2 => bill2
  | 3 => bill3
  | 4 => plain 4
  | 5 => bill5
  | 6 => bill6
  | 7 => bill7
  | 8 => plain 8
  | 9 => bill9
  | 10 => bill10
  | 11 => bill11
  | 12 => bill12
  | 13 => bill13
  | 14 => bill14
  | 15 => bill15
  | ⟨k+16,h⟩ => by omega
theorem lookupEq : ∀ m : Fin 16, ∀ n : Fin 15, plain m n.val = lookup m n.val
  | 0, n => checkbill0 n
  | 1, n => checkbill1 n
  | 2, n => checkbill2 n
  | 3, n => checkbill3 n
  | 4, n => rfl
  | 5, n => checkbill5 n
  | 6, n => checkbill6 n
  | 7, n => checkbill7 n
  | 8, n => rfl
  | 9, n => checkbill9 n
  | 10, n => checkbill10 n
  | 11, n => checkbill11 n
  | 12, n => checkbill12 n
  | 13, n => checkbill13 n
  | 14, n => checkbill14 n
  | 15, n => checkbill15 n
  | ⟨k+16,h⟩, _ => by omega
def stored (m : Fin 16) (e : Nat) : Nat :=
  if e < 15 then lookup m e else plain m e
theorem storedEq (m : Fin 16) (e : Nat) : stored m e = plain m e := by
  unfold stored
  split
  · rename_i h
    exact (lookupEq m ⟨e,h⟩).symm
  rfl
def backC (m : Fin 16) (p e a j : Nat) :=
  if m=4 then back m p e a j else if m=8 then back m p e a j else
    limb (2^928) (stored m e) (a*15+j)
theorem backEq : backC = back := by
  funext m p e a j
  unfold backC
  split
  · rfl
  rename_i h4
  split
  · rfl
  rename_i h8
  rw [storedEq]
  simp only [back,if_neg h4,if_neg h8]
  rfl
def foldedC (m : Fin 16) (p D j a : Nat) :=
  add D fun y => add y fun z =>
    let e := D-y+a
    let k := j-z
    if z ≤ j ∧ k ≤ e then
      frontSum D y z * (via e fun w => via k (backC m p w a)) * (2^42)^(44-(D+e))
    else 0

def rowC (p D : Nat) (m : Fin 16) :=
  add 6 fun a => add (D+a) fun j =>
    foldedC m p D j a * (mulDown D D * mulDown 6 a) * mixF m p D a j

def totalC (p D : Nat) :=
  ((List.finRange 16).map (rowC p D)).sum

def okC (p D : Nat) :=
  totalC p D * 2^320 ≤ RadiusMini.R22Grid.weight (29*D+p) *
    (2^500*(2^42)^44*den*2048^88)
theorem foldedEqC : foldedC = folded := by
  funext m p D j a; simp only [foldedC,folded,backEq]
theorem eqC (p D : Nat) : okG p D = okC p D := by
  have eq : rowG p D = rowC p D := by funext m; simp only [rowG,rowC,foldedEqC]
  simp only [okG,okC,totalG,totalC,eq]
#print axioms eqC
end RadiusMini.Trial
