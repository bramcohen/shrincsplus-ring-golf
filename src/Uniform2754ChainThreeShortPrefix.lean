import Uniform2754ChainThreeQuotient
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Fintype.Powerset

/-!
Short aligned prefixes in three_grid_aligned.short and three_grid_restarts.prefix.
A matrix entry bounds the mass for fixed input identities and output live count.
We sum over the equal owners and over the unused originals arriving in word two.
The WordMatrix proof must provide the entry bounds. The continuation may in
particular be an indicator of one end census.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three.ShortPrefix
open Finset
open _root_.Uniform2754.ChainThree.Quotient
noncomputable section

/-- Centered, unused, released in the first word, released in the last word. -/
structure End where
  live : ℕ
  unused : ℕ
  old : ℕ
  recent : ℕ
deriving DecidableEq

def four (n c l : ℕ) : End := ⟨l+1,n-c,0,c-l⟩
def eight (n c l a k : ℕ) : End := ⟨k,n-c-a,c-l,l+a+1-k⟩

theorem fourCount {n c l : ℕ} (hc : c ≤ n) (hl : l ≤ c) :
    let z := four n c l
    z.live + z.unused + z.old + z.recent = n+1 := by
  simp only [four]
  omega

theorem eightCount {n c l a k : ℕ} (hc : c ≤ n) (hl : l ≤ c)
    (ha : a ≤ n-c) (hk : k ≤ l+a+1) :
    let z := eight n c l a k
    z.live + z.unused + z.old + z.recent = n+1 := by
  simp only [eight]
  omega

/-- At both cuts we have n = row+1 ordinary owners. The empty equal-owner
subset contributes zero because the first pass needs an equal owner. -/
def owner (w n c : ℕ) : ℚ :=
  if c = 0 then 0 else (n.choose c : ℚ) * ((w-1 : ℕ) : ℚ)^(n-c) / (w:ℚ)^n

theorem ownerNonneg (w n c : ℕ) : 0 ≤ owner w n c := by
  unfold owner
  split <;> positivity

theorem ownerSum (w n : ℕ) (f : ℕ → ℚ) :
    (∑ K : Finset (Fin n), if K.card = 0 then (0:ℚ) else
      ((w-1 : ℕ) : ℚ)^(n-K.card) / (w:ℚ)^n * f K.card) =
    ∑ c ∈ range (n+1), owner w n c * f c := by
  rw [← powerset_univ, sum_powerset_apply_card (fun c =>
    if c = 0 then (0:ℚ) else ((w-1 : ℕ) : ℚ)^(n-c) / (w:ℚ)^n * f c)]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply sum_congr rfl
  intro c _
  unfold owner
  split <;> ring

theorem arrivalSum (u : ℕ) (f : ℕ → ℚ) :
    (∑ K : Finset (Fin u), f K.card) =
    ∑ a ∈ range (u+1), (u.choose a : ℚ) * f a := by
  rw [← powerset_univ, sum_powerset_apply_card f]
  simp only [card_univ, Fintype.card_fin, nsmul_eq_mul]

abbrev Matrix (α : Type) := ℕ → ℕ → ℕ → α

def mid (w n : ℕ) (start : Matrix ℕ) (c l : ℕ) :=
  ⌈owner w n c * (start c 0 l : ℚ)⌉₊

def finish (S u a v m : ℕ) := ceilDiv (v * u.choose a * m) S

/-- At a fixed (l,u,x), c=n-u is determined. Consequently mid has
only one summand for each first-word census. -/
theorem mid_unique {n c c' : ℕ} (hc : c ≤ n) (hc' : c' ≤ n)
    (h : n-c = n-c') : c = c' := by omega

variable {S : ℕ} {A B : Matrix ℚ} {M N : Matrix ℕ}

def Bounds (S : ℕ) (A : Matrix ℚ) (M : Matrix ℕ) :=
  ∀ l a k, 0 ≤ A l a k ∧ A l a k ≤ (M l a k : ℚ) / S

theorem midBound (hS : 0 < S) (hm : Bounds S A M) (w n c l : ℕ) :
    owner w n c * A c 0 l ≤ (mid w n M c l : ℚ) / S := by
  refine (mul_le_mul_of_nonneg_left (hm c 0 l).2 (ownerNonneg w n c)).trans ?_
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity)

theorem finishBound (hS : 0 < S) (hm : Bounds S A M) (hn : Bounds S B N)
    (w n c l a k : ℕ) :
    owner w n c * A c 0 l * ((n-c).choose a : ℚ) * B l a k ≤
      (finish S (n-c) a (mid w n M c l) (N l a k) : ℚ) / S := by
  have cp : 0 ≤ ((n-c).choose a : ℚ) := by positivity
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (midBound hS hm w n c l) cp)
    (hn l a k).2 (hn l a k).1 (by positivity)).trans ?_
  calc
    _ = ((↑(mid w n M c l * (n-c).choose a * N l a k) : ℚ) / S) / S := by
      push_cast
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (div_le_ceilDiv hS) (by positivity)

def oneWord (i : ℕ) (f : ℕ → ℕ → ℚ) (g : End → ℚ) :=
  ∑ c ∈ range (i+2), ∑ l ∈ range (c+1), f c l * g (four (i+1) c l)

def twoWords (i : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℚ) (g : End → ℚ) :=
  ∑ c ∈ range (i+2), ∑ l ∈ range (c+1), ∑ a ∈ range (i+1-c+1),
    ∑ k ∈ range (l+a+2), f c l a k * g (eight (i+1) c l a k)

theorem cutFour (hS : 0 < S) (hm : Bounds S A M)
    (i : ℕ) (g : End → ℚ) (hg : ∀ z, 0 ≤ g z) :
    oneWord i (fun c l => owner 64 (i+1) c * A c 0 l) g ≤
    oneWord i (fun c l => (mid 64 (i+1) M c l : ℚ) / S) g := by
  refine sum_le_sum fun c _ => sum_le_sum fun l _ => ?_
  exact mul_le_mul_of_nonneg_right (midBound hS hm _ _ _ _) (hg _)

theorem cutEight (hS : 0 < S) (hm : Bounds S A M) (hn : Bounds S B N)
    (i w : ℕ) (g : End → ℚ) (hg : ∀ z, 0 ≤ g z) :
    twoWords i (fun c l a k =>
      owner w (i+1) c * A c 0 l * ((i+1-c).choose a : ℚ) * B l a k) g ≤
    twoWords i (fun c l a k =>
      (finish S (i+1-c) a (mid w (i+1) M c l) (N l a k) : ℚ) / S) g := by
  refine sum_le_sum fun c _ => sum_le_sum fun l _ => sum_le_sum fun a _ =>
    sum_le_sum fun k _ => ?_
  exact mul_le_mul_of_nonneg_right (finishBound hS hm hn _ _ _ _ _ _) (hg _)

/-- Keep the owner identities until the first matrix bound has been
applied. The carrier adds one live center only at settlement here. -/
theorem labelledFour (hS : 0 < S) (hm : Bounds S A M)
    (i : ℕ) (g : End → ℚ) (hg : ∀ z, 0 ≤ g z) :
    (∑ K : Finset (Fin (i+1)), if K.card = 0 then (0:ℚ) else
      (63:ℚ)^(i+1-K.card) / 64^(i+1) *
        ∑ l ∈ range (K.card+1), A K.card 0 l * g (four (i+1) K.card l)) ≤
    oneWord i (fun c l => (mid 64 (i+1) M c l : ℚ) / S) g := by
  refine le_trans (le_of_eq ?_) (cutFour hS hm i g hg)
  let f := fun c => ∑ l ∈ range (c+1), A c 0 l * g (four (i+1) c l)
  have h := ownerSum 64 (i+1) f
  norm_num only [Nat.cast_ofNat, show (64-1:ℕ) = 63 by decide] at h
  rw [h]
  simp only [oneWord, f, mul_sum, mul_assoc]

/-- Choose the second arrivals only from the n-c different owners.
The c-l earlier exits have no return through site eight. Sum each
arrival subset once before applying the second ceiling. -/
theorem labelledEight (hS : 0 < S) (hm : Bounds S A M) (hn : Bounds S B N)
    (i w : ℕ) (g : End → ℚ) (hg : ∀ z, 0 ≤ g z) :
    (∑ K : Finset (Fin (i+1)), if K.card = 0 then (0:ℚ) else
      ((w-1 : ℕ) : ℚ)^(i+1-K.card) / (w:ℚ)^(i+1) *
        ∑ l ∈ range (K.card+1), A K.card 0 l *
          ∑ J : Finset (Fin (i+1-K.card)), ∑ k ∈ range (l+J.card+2),
            B l J.card k * g (eight (i+1) K.card l J.card k)) ≤
    twoWords i (fun c l a k =>
      (finish S (i+1-c) a (mid w (i+1) M c l) (N l a k) : ℚ) / S) g := by
  refine le_trans (le_of_eq ?_) (cutEight hS hm hn i w g hg)
  let F := fun c l a => ∑ k ∈ range (l+a+2), B l a k * g (eight (i+1) c l a k)
  let f := fun c => ∑ l ∈ range (c+1), A c 0 l *
    ∑ J : Finset (Fin (i+1-c)), F c l J.card
  rw [ownerSum w (i+1) f]
  unfold twoWords
  refine sum_congr rfl fun c _ => ?_
  unfold f
  rw [mul_sum]
  refine sum_congr rfl fun l _ => ?_
  rw [arrivalSum (i+1-c) (F c l)]
  simp only [F, mul_sum, mul_assoc]

#print axioms labelledFour
#print axioms labelledEight
#print axioms ownerSum
#print axioms arrivalSum
#print axioms cutFour
#print axioms cutEight
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three.ShortPrefix
