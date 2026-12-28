import LateDirectRate
import LateDirectSharedRun

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric
open Finset Paths _root_.Uniform2754.LateProduct.Fast.Direct
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000

def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => total f m + f m

theorem total_eq (f : ℕ → ℕ) (m : ℕ) : total f m = ∑ j ∈ range m, f j := by
  induction m with
  | zero => simp [total]
  | succ m ih => rw [total, ih, sum_range_succ]

def times (x y : ℕ) := if x = 0 then 0 else x * y

theorem times_eq (x y : ℕ) : times x y = x * y := by
  unfold times
  split <;> simp_all

def dot (u b k e l : ℕ) (i : Bool) (G : Gain) :=
  total (fun s =>
    let pair := fun a => times (rate u b k e l i true a s) (G true a s) +
      times (rate u b k e l i false a s) (G false a s)
    pair 0 + (pair 1 + pair 2)) (k+e+l+1)

theorem dot_eq (u b k e l : ℕ) (i : Bool) (G : Gain) (h : k+e+l ≤ 28) :
    dot u b k e l i G = applyPacked (deck u b) 0 28 k (e+l) i G e := by
  rw [packet u b 0 k e l i G h, dot, total_eq]
  simp [Fin.sum_univ_succ, Fintype.sum_bool, times_eq, add_assoc, add_comm, add_left_comm]

def triangle (u b n k : ℕ) (L : List Packed.Pair) (m : ℕ) (H : ℕ → ℕ → ℕ) :=
  let R := Packed.base L
  let Z := Packed.packed L n
  total (fun d => (den u b)^(n-d) * total (fun e =>
    times ((Z / R^slot n d e) % R) (Packed.bump b n k H e (d-e))) (d+1)) (min (n+1) m)

theorem triangle_eq (u b n k : ℕ) (L : List Packed.Pair) (m : ℕ) (H : ℕ → ℕ → ℕ) :
    triangle u b n k L m H = compact u b n k L m H := by
  simp only [triangle, compact, batchRow, total_eq, times_eq, unpackAt]

def detail (u b n : ℕ) (Q : Page) (i : Bool) (age : ℕ) (w : Window) :=
  triangle u b n w.k (rates u b n age w) (cut b n w.k) (fun e l =>
    dot u b w.k e l i (next n b Q age w (w.k+(e+l))))

def tail (u b n : ℕ) (Q : Page) (i : Bool) (k c : ℕ) :=
  if n < c then 0 else
  triangle u b n k (Packed.pool u b n k (n-k)) (n+1) (fun e l =>
    if e+l < c then 0 else dot u b k e l i (fun o _ s => Q.pool o s))

variable {u b n : ℕ}

theorem detail_eq (hu : Width u) (hn : n ≤ 28) (Q : Page) (i : Bool) (age : ℕ)
    (w : Window) (hw : w.k+w.x+w.y+w.z ≤ n) :
    detail u b n Q i age w = low u b n (deck u b) Q i age w := by
  have len : w.k + (rates u b n age w).length ≤ n := by
    have size (a t m : ℕ) : (Packed.cohort (den u b) a t m).length = m := by
      cases m <;> simp [Packed.cohort]
    unfold rates
    split_ifs <;> simp only [Packed.detail, List.length_append, List.length_replicate, size] <;> omega
  rw [detail, triangle_eq, low, ← leftCut, ← leftCut]
  refine sameBranch (Packed.denPos hu b) _ len _ _ ?_
  intro e l he
  rw [dot_eq _ _ _ _ _ _ _ (by omega)]

theorem tail_eq (hu : Width u) (hn : n ≤ 28) (Q : Page) (i : Bool) (k c : ℕ) (hk : k ≤ n) :
    tail u b n Q i k c = high u b n (deck u b) Q i k c := by
  unfold tail high
  split
  · have hc : min (n+1) c = n+1 := by omega
    simp only [Larger.poolRows, compact, hc, min_self, Nat.sub_self]
  have len : k + (Packed.pool u b n k (n-k)).length ≤ n := by
    simp only [Packed.pool, List.length_append, List.length_replicate]
    omega
  rw [triangle_eq, ← leftCut, ← Larger.poolRowsEq, Larger.fallback]
  refine sameBranch (Packed.denPos hu b) _ len _ _ ?_
  intro e l he
  rw [if_pos (by omega : e+l < n+1), dot_eq _ _ _ _ _ _ _ (by omega)]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric
