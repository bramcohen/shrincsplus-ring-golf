import LateDirectBank

namespace Uniform2754.LateProduct.Fast.Bank.Run
set_option maxHeartbeats 1400000

def arg {α : Type} (x : Nat) (f : Nat → α) : α :=
  match x with
  | 0 => f 0
  | j+1 => f (j+1)

def get (stream : Nat → Nat) (w j : Nat) :=
  arg j fun t => arg (t >>> 8) fun k =>
    (stream k >>> (w * (t &&& 255))) &&& (2^w-1)

def total (f : Nat → Nat) (n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun k v => Nat.add v (f k)) n

def slice (T : Table) (pos N : Nat) (G : Nat → Nat) :=
  arg (get T.heads 28 pos) fun h =>
  let a := (h >>> 5) &&& 31
  let len := min (h &&& 31) (N-a)
  total (fun r => Nat.mul
    (arg (get T.body 21 ((h >>> 10)+r)) decode)
    (arg (a+r) G)) len

def product (T : Table) (f k e l : Nat) (i : Bool) (G : Bool → Nat → Nat → Nat) :=
  let go := fun o t => slice T (fine f k e l i o t) (k+e+l+1) (G o t)
  Nat.add (Nat.add (go true 0) (go true 2)) (Nat.add (go false 0) (go false 2))

theorem arg_eq {α : Type} (x : Nat) (f : Nat → α) : arg x f = f x := by cases x <;> rfl

theorem get_eq (stream : Nat → Nat) (w j : Nat) : get stream w j = field stream w j := by
  simp only [get,arg_eq,field]

theorem succ (f : Nat → Nat) (n : Nat) : total f (n+1) = total f n + f n := rfl

theorem interval (a c : Nat) (F G : Nat → Nat) (N : Nat) :
    total (fun r => F r * G (a+r)) (min c (N-a)) =
      total (fun s => (if a ≤ s ∧ s < a+c then F (s-a) else 0) * G s) N := by
  induction N with
  | zero => rw [show min c (0-a) = 0 by omega]; rfl
  | succ N ih =>
    rw [succ _ N]
    by_cases h : a ≤ N ∧ N < a+c
    · rw [if_pos h,show min c (N+1-a) = min c (N-a)+1 by omega,succ,ih,
        show min c (N-a) = N-a by omega, Nat.add_sub_of_le h.1]
    rw [if_neg h,show min c (N+1-a) = min c (N-a) by omega,ih,Nat.zero_mul,Nat.add_zero]

theorem slice_eq (T : Table) (pos N : Nat) (G : Nat → Nat) :
    slice T pos N G = total (fun s => read T pos s * G s) N := by
  let h := field T.heads 28 pos
  simp only [slice,get_eq,arg_eq,read]
  exact interval ((h >>> 5) &&& 31) (h &&& 31)
    (fun r => decode (field T.body 21 ((h >>> 10)+r))) G N

end Uniform2754.LateProduct.Fast.Bank.Run
