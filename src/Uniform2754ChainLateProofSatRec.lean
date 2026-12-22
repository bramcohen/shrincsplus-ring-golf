import Uniform2754ChainPrefixProofLarger
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Finset Batch
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

structure Page where
  fine : Bool → ℕ → Window → ℕ
  pool : Bool → ℕ → ℕ

def zero : Page := ⟨fun _ _ _ => 0, fun _ _ => 0⟩

def cut (b n k : ℕ) := if b = 0 then n+1 else 11-k

def up4 (x : ℕ) := (x+3)/4*4

def depth (b age : ℕ) (w : Window) (j : ℕ) :=
  if (b = 0 ∨ j ≤ 5) ∧ j+w.x+w.y ≤ 9 then min 3 (age+1) else 1

def shift (n age : ℕ) (w : Window) (j a s d : ℕ) : Window :=
  if d = 1 then
    ⟨s,j-s,0,min (n-j) (up4 (w.x + if age = 1 then w.z else w.y)),Badges.raise a,0,0⟩
  else if d = 2 then
    ⟨s,j-s,w.x,min (n-j-w.x) (up4 w.z),Badges.raise a,w.tx,0⟩
  else move w n j s (Badges.raise a)

def next (n b : ℕ) (Q : Page) (age : ℕ) (w : Window) (j : ℕ) : Gain :=
  fun o a s =>
    if 10 < s then Q.pool o s else
    let d := depth b age w j
    Q.fine o d (shift n age w j a s d)

def rates (u b n age : ℕ) (w : Window) : List Packed.Pair :=
  let D := den u b
  let f := List.replicate (n-w.k-w.x-w.y-w.z) (Packed.old u b)
  if age = 1 then
    List.replicate (min 1 w.z) (Packed.band D 0 4) ++
      (Packed.cohort D 3 2 (w.z-1) ++ f)
  else if age = 2 then
    Packed.cohort D 2 w.ty w.y ++ (Packed.cohort D 3 2 w.z ++ f)
  else Packed.detail u b n w

def low (u b n : ℕ) (A : Deck) (Q : Page) (i : Bool) (age : ℕ) (w : Window) :=
  compact u b n w.k (rates u b n age w) (cut b n w.k) (fun e l =>
    applyPacked A 0 28 w.k (e+l) i (next n b Q age w (w.k+(e+l))) e)

def high (u b n : ℕ) (A : Deck) (Q : Page) (i : Bool) (k c : ℕ) :=
  let f := Larger.poolRows u b n 0 28 A k (n-k) i (fun o s _ => Q.pool o s)
  f (n+1) - f c

def unitSize (n : ℕ) := 2^(38*n+89-240)

def roundUp (n v : ℕ) := unitSize n * Packed.upward v (unitSize n)

def advance (u b n : ℕ) (A : Deck) (I Q : Page) : Page where
  fine i age w := roundUp n (I.fine i age w + (if b = 10 then 0 else
    Packed.upward (low u b n A Q i age w + high u b n A Q i w.k (cut b n w.k))
      (Packed.scale u b n 1)) + 12)
  pool i k := roundUp n (I.pool i k + (if b = 10 then 0 else
    Packed.upward (high u b n A Q i k 0) (Packed.scale u b n 1)) + 12)

def run (u n : ℕ) (A : ℕ → Deck) (I : ℕ → Page) : ℕ → Page
  | 0 => advance u 10 n (A 10) (I 10) zero
  | d+1 => advance u (10-(d+1)) n (A (10-(d+1))) (I (10-(d+1))) (run u n A I d)

def result (u n : ℕ) (A : ℕ → Deck) (I : ℕ → Page) :=
  ∑ k ∈ range (n+1), n.choose k * (u-1)^(n-k) * (run u n A I 10).fine false 3 (origin k)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
