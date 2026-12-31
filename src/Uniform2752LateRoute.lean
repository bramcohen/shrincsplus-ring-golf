import Uniform2754ChainLateProofSatRec
import Uniform2754BlockFoldGeneric

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Finset Batch
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

abbrev Cell := (Bool × ℕ × Window) ⊕ (Bool × ℕ)
def readPage (P : Page) : Cell → ℕ
  | .inl (i,d,w) => P.fine i d w
  | .inr (i,k) => P.pool i k
def restore (f : Cell → ℕ) : Page where
  fine i d w := f (.inl (i,d,w))
  pool i k := f (.inr (i,k))
def route (n b age : ℕ) (w : Window) (j : ℕ) (o : Bool) (a s : ℕ) : Cell :=
  if 10 < s then .inr (o,s) else
    let d := depth b age w j
    .inl (o,d,shift n age w j a s d)
theorem next_route (n b : ℕ) (Q : Page) (age : ℕ) (w : Window)
    (j : ℕ) (o : Bool) (a s : ℕ) :
    next n b Q age w j o a s = readPage Q (route n b age w j o a s) := by
  unfold next route
  split <;> rfl

theorem full_move (n b age : ℕ) (w : Window) (j a s : ℕ)
    (h : depth b age w j = 3) :
    shift n age w j a s (depth b age w j) = move w n j s (Badges.raise a) := by
  simp [h, shift]

def satBlock (u n : ℕ) (A : ℕ → Deck) (I : ℕ → Page) (t : ℕ)
    (f : Cell → ℕ) : Cell → ℕ :=
  let b := 10-t
  readPage (advance u b n (A b) (I b) (restore f))

private theorem restore_read (P : Page) : restore (readPage P) = P := by
  cases P
  rfl

private theorem fold_last (K : ℕ → _root_.Uniform2754.BlockFold.Kernel Cell ℕ)
    (xs : List ℕ) (t : ℕ) (f : Cell → ℕ) :
    _root_.Uniform2754.BlockFold.foldVal K (xs ++ [t]) f =
      K t (_root_.Uniform2754.BlockFold.foldVal K xs f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons b bs ih => exact ih (K b f)

theorem sat_fold (u n : ℕ) (A : ℕ → Deck) (I : ℕ → Page) (d : ℕ) :
    readPage (run u n A I d) =
      _root_.Uniform2754.BlockFold.foldVal (satBlock u n A I)
        (List.range (d+1)) (readPage zero) := by
  induction d with
  | zero =>
    rw [List.range_succ, List.range_zero, fold_last, _root_.Uniform2754.BlockFold.foldVal,
      satBlock, restore_read]
    rfl
  | succ d ih =>
    rw [List.range_succ, fold_last, ← ih, satBlock, restore_read]
    rfl

theorem result_fold (u n : ℕ) (A : ℕ → Deck) (I : ℕ → Page) :
    result u n A I =
      ∑ k ∈ range (n+1), n.choose k * (u-1)^(n-k) *
        _root_.Uniform2754.BlockFold.foldVal (satBlock u n A I)
          (List.range (10+1)) (readPage zero) (.inl (false,3,origin k)) := by
  simp only [← sat_fold u n A I 10, result, readPage]

#print axioms next_route
#print axioms full_move
#print axioms restore_read
#print axioms fold_last
#print axioms sat_fold
#print axioms result_fold
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
