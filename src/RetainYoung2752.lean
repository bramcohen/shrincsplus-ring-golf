import RetainTransition2752
import Uniform2754ChainRadiusProofJointShiftLight

namespace RetainPacked2752
open RetainBatch2752
set_option autoImplicit false

def store (f : Nat → Nat → Nat) (z : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f z 0 % 2^192 + 2^192 * (f z 1 % 2^192 + 2^192 * store f (z+1) n)

def oldStore (q : Nat) (W : State → Nat) (w : State) :=
  store (fun z t => W {w with z := z, tz := t}) 0 (q-w.k-w.x-w.y+1)

def slots (q : Nat) (w : State) := 198 + 14 * (q-w.k-w.x-w.y+w.y)

def youngWord (u b q : Nat) (W : State → Nat) (w : State) :=
  AgeWords.packed q (slots q w) (2*(den u b/4096)) (num u b) (q-w.k-w.x-w.y)
    w.y w.ty (oldStore q W w)

def newEntry (q : Nat) (w : State) (P : Nat) : Entry :=
  ⟨w, fun r => AgeWords.read (slots q w) r P⟩

def keep (q : Nat) (w : State) (P : Nat) : Batch Entry :=
  if P = 0 then [] else [(newEntry q w P,1)]

theorem add_zero (n : Nat) : add (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [add, ih]

theorem emptyPrice (u b q : Nat) (F : Price) (w : State) :
    freshPrice u b q F (newEntry q w 0) = 0 := by
  have zero (r : Nat) : AgeWords.read (slots q w) r 0 = 0 := by
    simp [AgeWords.read, Nat.shiftRight_eq_div_pow]
  have guard (n : Nat) : pay 0 n = 0 := rfl
  have free : cost 5 u b q w false false (fun _ => 0) F = fun _ => 0 := by
    funext n
    simp only [cost, bill, guard, add_zero, Nat.zero_mul, ite_self, tags, tagCost, if_true,
      Nat.add_zero, Nat.mul_zero]
  simp only [freshPrice, newEntry, zero, free, add_zero]

theorem keep_eq (u b q : Nat) (F : Price) (w : State) (P : Nat) :
    value (freshPrice u b q F) (keep q w P) = freshPrice u b q F (newEntry q w P) := by
  by_cases h : P = 0
  · simp only [h, keep, if_true, value, emptyPrice]
  · simp only [keep, if_neg h, value, Nat.one_mul, Nat.add_zero]

def youngList (u b q : Nat) (W : State → Nat) : Batch Entry :=
  concat (fun k => concat (fun x => concat (fun y => concat (fun a => concat (fun t =>
    let w : State := ⟨k,x,y,0,a,t,0⟩
    keep q w (youngWord u b q W w))
    (min y 1+1)) (min x 1+1)) (q-k-x+1)) (q-k+1)) (q+1)

end RetainPacked2752
