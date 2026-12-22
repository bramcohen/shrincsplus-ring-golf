import Uniform2754ChainFootprintGather
import Uniform2754ChainFootprintBlend

/-! Encode all admissible survivor counts and old loads in a single pair. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather
open Finset _root_.Alias29.Radix Sparse
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 52000
set_option exponentiation.threshold 20000000
set_option Elab.async false

def gridValue (N d R T : ℕ) (F : ℕ → ℕ → ℕ) :=
  _root_.Alias29.Radix.encode T (N-d+1) (fun k => _root_.Alias29.Radix.encode R (k+d+1) (F k))

theorem grid_add (N d R T : ℕ) (F G : ℕ → ℕ → ℕ) :
    gridValue N d R T F + gridValue N d R T G =
      gridValue N d R T (fun k s => F k s + G k s) := by
  simp only [gridValue,_root_.Alias29.Radix.encode,add_mul,sum_add_distrib]

theorem mix_encode (d m R : ℕ) (F : ℕ → ℕ → ℕ) :
    mixN d (fun e => _root_.Alias29.Radix.encode R m (F e)) =
      _root_.Alias29.Radix.encode R m (fun j => mixN d (fun e => F e j)) := by
  simp only [mixN,_root_.Alias29.Radix.encode,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem grid_mix (N d R T : ℕ) (F : ℕ → ℕ → ℕ → ℕ) :
    mixN d (fun e => gridValue N d R T (F e)) =
      gridValue N d R T (fun k s => mixN d (fun e => F e k s)) := by
  simp only [gridValue,mix_encode]

theorem digit_lt (m R : ℕ) (f : ℕ → ℕ) (h : _root_.Alias29.Radix.encode 1 m f < R) (j : ℕ) (hj : j < m) :
    f j < R := by
  simp only [_root_.Alias29.Radix.encode,one_pow,mul_one] at h
  exact lt_of_le_of_lt (single_le_sum (f:=f) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)) h

theorem pack_lt (m R : ℕ) (f : ℕ → ℕ) (h : ∀ j < m, f j < R) :
    _root_.Alias29.Radix.encode R m f < R^m := by
  induction m with
  | zero => simp [_root_.Alias29.Radix.encode]
  | succ m ih =>
    have t := ih (fun j hj => h j (by omega))
    rw [_root_.Alias29.Radix.encode,sum_range_succ,pow_succ']
    apply lt_of_lt_of_le (Nat.add_lt_add_right t (f m*R^m))
    rw [Nat.add_comm,← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (h m (by omega))

def read (N k s R Z : ℕ) := ((Z / (R^(N+1))^k) % R^(N+1)) / R^s % R

theorem grid_read (N d : ℕ) (F : ℕ → ℕ → ℕ) (k s R : ℕ)
    (hk : k+d ≤ N) (hs : s ≤ k+d) (h : gridValue N d 1 1 F < R) :
    read N k s R (gridValue N d R (R^(N+1)) F) = F k s := by
  have hr := lt_of_le_of_lt (Nat.zero_le _) h
  have row : ∀ j < N-d+1, _root_.Alias29.Radix.encode 1 (j+d+1) (F j) < R :=
    digit_lt (N-d+1) R _ h
  have cap : ∀ j < N-d+1, _root_.Alias29.Radix.encode R (j+d+1) (F j) < R^(N+1) := by
    intro j hj
    exact lt_of_lt_of_le (pack_lt _ _ _ (digit_lt _ _ _ (row j hj)))
      (Nat.pow_le_pow_right hr (by omega))
  rw [read,gridValue,← unpackAt,← unpackAt,extract _ (pow_pos hr _) _ _ cap _ (by omega),
    extract _ hr _ _ (digit_lt _ _ _ (row k (by omega))) _ (by omega)]

def Rows (A : Deck) (N u b : ℕ) := ∀ d e, d ≤ N → e ≤ d → ∀ R T i o (a : Fin 3),
  matrix u b e (d-e) R T (N-d) i o a.val =
    gridValue N d R T (fun k s => atCell A N k e (d-e) i o a.val s)

theorem three_rows (A : Deck) (N u b d e R T : ℕ) (i o : Bool) (rows : Rows A N u b)
    (hd : d ≤ N) (he : e ≤ d) :
    matrixAll u b e (d-e) R T (N-d) i o =
      gridValue N d R T (fun k s => Blend.three (atCell A N k e (d-e) i) o s) := by
  let G := fun a k s => atCell A N k e (d-e) i o a s
  trans gridValue N d R T (G 0) + gridValue N d R T (G 1) + gridValue N d R T (G 2)
  · have t (a : Fin 3) := rows d e hd he R T i o a
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (t 0) (t 1)) (t 2)
  · rw [grid_add,grid_add]
    rfl

theorem rowSum_eq (f : ℕ → ℕ) (m : ℕ) :
    Blend.rowSum f m = ∑ e ∈ range m, f e := by
  induction m with
  | zero => simp [Blend.rowSum]
  | succ m ih => rw [Blend.rowSum,ih,sum_range_succ]

theorem pooled_grid (A : Deck) (N u b d R T : ℕ) (i o : Bool)
    (rows : Rows A N u b) (hd : d ≤ N) (lifted : Lifted u b R T (N-d))
    (thin : Thin u b R T (N-d)) :
    pooled u b d R T (N-d) i o =
      gridValue N d R T (fun k s => Blend.combine A N k d i o s) := by
  rw [←pooled_eq _ _ _ _ _ _ _ _ lifted thin]
  let F := fun e k s => Blend.three (atCell A N k e (d-e) i) o s
  trans mixN d (fun e => gridValue N d R T (F e))
  · apply sum_congr rfl
    intro e he
    exact congrArg (d.choose e * ·) (three_rows A N u b d e R T i o rows hd (Nat.le_of_lt_succ (mem_range.mp he)))
  · rw [grid_mix]
    simp only [Blend.combine,rowSum_eq,mixN,F]

def price (u b N d : ℕ) (i o : Bool) :=
  let R := sparse u b d 1 1 (N-d) i o + 1
  (R,sparse u b d R (R^(N+1)) (N-d) i o)

theorem price_eq (A : Deck) (N u b d k s : ℕ) (i o : Bool)
    (rows : Rows A N u b)
    (lifted : ∀ R T, Lifted u b R T (N-d)) (thin : ∀ R T, Thin u b R T (N-d))
    (hk : k+d ≤ N) (hs : s ≤ k+d) :
    read N k s (price u b N d i o).1 (price u b N d i o).2 = Blend.combine A N k d i o s := by
  have conv (R T) := pooled_grid A N u b d R T i o rows (by omega) (lifted R T) (thin R T)
  simp only [price,sparse_eq,conv]
  exact grid_read N d (fun k s => Blend.combine A N k d i o s) k s _ hk hs (Nat.lt_succ_self _)

#print axioms price_eq

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather
