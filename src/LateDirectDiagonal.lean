import LateDirectBranch
import LateDirectTerminal
import Uniform2754ChainLateProofSatPooled

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
open Finset Sparse
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

def lift (L : List Packed.Pair) : List Packed.Pair :=
  L.map fun v _ => max (v false) (v true)

theorem below (D : ℕ) (L : List Packed.Pair) :
    Below (L.map (Packed.fraction D)) ((lift L).map (Packed.fraction D)) := by
  induction L with
  | nil => exact fun _ _ _ _ => le_rfl
  | cons v L ih =>
    simp only [lift, List.map_cons] at ih ⊢
    refine push ?_ ?_ ?_ ih
    · constructor
      · change (0:ℚ) ≤ (v false:ℚ)/D
        positivity
      · change (0:ℚ) ≤ (v true:ℚ)/D
        positivity
    · constructor
      · change (v false:ℚ)/D ≤ (max (v false) (v true):ℕ)/ (D:ℚ)
        exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_left (v false) (v true)) (by positivity)
      · change (v true:ℚ)/D ≤ (max (v false) (v true):ℕ)/ (D:ℚ)
        exact div_le_div_of_nonneg_right (by exact_mod_cast le_max_right (v false) (v true)) (by positivity)
    · intro p hp
      obtain ⟨r, _, rfl⟩ := List.mem_map.mp hp
      constructor
      · change (0:ℚ) ≤ (r false:ℚ)/D
        positivity
      · change (0:ℚ) ≤ (r true:ℚ)/D
        positivity

variable {n : ℕ} {L : List Packed.Pair}

theorem branch_le {u : ℕ} (hu : Width u) (hl : L.length ≤ n) (b k : ℕ) (H : ℕ → ℕ → ℕ) :
    Packed.branch u b n k L H ≤ Packed.branch u b n k (lift L) H := by
  have hp : 0 < Packed.scale u b n 1 := by
    have h := (Paths.limits b).1
    have d := Packed.denPos (u := u) hu b
    unfold Packed.scale denominator
    positivity
  let F := fun a l => (Packed.bump b n k H a l : ℚ) / (denominator b n * 1 : ℕ)
  have x := below (den u b) L F (fun _ _ => by unfold F; positivity) 0 0
  have hv : (lift L).length ≤ n := by simpa [lift] using hl
  rw [Packed.scheduleNat L n _ (denominator b n * 1) (Packed.denPos hu b) hl F
      (Packed.bump b n k H) (by intros; rfl),
    Packed.scheduleNat (lift L) n _ (denominator b n * 1) (Packed.denPos hu b) hv F
      (Packed.bump b n k H) (by intros; rfl)] at x
  have h : (Packed.branch u b n k L H : ℚ) / Packed.scale u b n 1 ≤
      (Packed.branch u b n k (lift L) H : ℚ) / Packed.scale u b n 1 := by
    simpa only [Packed.branch, Packed.scale, Nat.cast_mul, Nat.cast_pow, div_mul_eq_div_div] using x
  rw [div_le_div_iff_of_pos_right (by exact_mod_cast hp : (0:ℚ) < Packed.scale u b n 1)] at h
  exact_mod_cast h

def blend (H : ℕ → ℕ → ℕ) (d : ℕ) :=
  total (fun e => d.choose e * H e (d-e)) (d+1)

def suffix (u b n k : ℕ) (L : List Packed.Pair) (c : ℕ) (G : ℕ → ℕ) :=
  total (fun d => if c ≤ d then Blend.weight u b n k (lift L) d * G d else 0) (n+1)

theorem suffix_eq (u : ℕ) (hl : L.length ≤ n) (b k c : ℕ) (H : ℕ → ℕ → ℕ) :
    Packed.branch u b n k (lift L) (fun e l => if e+l < c then 0 else H e l) =
      suffix u b n k L c (blend H) := by
  have symm : ∀ p ∈ lift L, p true = p false := by
    intro p hp
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp
    rfl
  have co := (Blend.coeff_spec n (lift L) (by simpa [lift] using hl) symm).1
  rw [Packed.branch, grade, suffix, total_eq]
  refine sum_congr rfl fun d hd => ?_
  have dn := Nat.le_of_lt_succ (mem_range.mp hd)
  by_cases hc : c ≤ d
  · rw [if_pos hc, batchRow, Blend.weight, blend, total_eq, mul_sum, mul_sum]
    refine sum_congr rfl fun e he => ?_
    have ed := Nat.le_of_lt_succ (mem_range.mp he)
    rw [unpackAt, co d e dn ed, Packed.bump, Nat.add_sub_of_le ed, if_neg (by omega : ¬d < c),
      Nat.add_assoc k e, Nat.add_sub_of_le ed]
    ac_rfl
  rw [if_neg hc, batchRow]
  suffices h : ∀ e ∈ range (d+1), Packed.bump b n k
      (fun e l => if e+l < c then 0 else H e l) e (d-e) = 0 by
    rw [sum_eq_zero (fun e he => by rw [h e he,mul_zero]),mul_zero]
  intro e he
  have ed := Nat.le_of_lt_succ (mem_range.mp he)
  simp only [Packed.bump, Nat.add_sub_of_le ed, if_pos (by omega : d < c), mul_zero]

theorem cut_le {u : ℕ} (hu : Width u) (hl : L.length ≤ n) (b k c : ℕ) (H : ℕ → ℕ → ℕ) (G : ℕ → ℕ)
    (upper : ∀ d ≤ n, c ≤ d → blend H d ≤ G d) :
    triangle u b n k L (n+1) H ≤ triangle u b n k L c H + suffix u b n k L c G := by
  rw [triangle_eq, triangle_eq, Nat.add_comm (compact _ _ _ _ _ _ _) _, ← Nat.sub_le_iff_le_add, ← rightCut]
  refine (branch_le hu hl b k _).trans ?_
  rw [suffix_eq u hl, suffix, suffix, total_eq, total_eq]
  refine sum_le_sum fun d hd => ?_
  split
  · next h => exact Nat.mul_le_mul_left _ (upper d (Nat.le_of_lt_succ (mem_range.mp hd)) h)
  exact le_rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat.Numeric.Diagonal
