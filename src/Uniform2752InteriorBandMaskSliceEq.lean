import Uniform2752InteriorBandMaskSlice

/-! The indexed grid lemma (J3Packed2752 section 2): `Core.masks` is the table of
its slices, `masks K P M = (range k).mapM fun c => (range count).mapM fun m =>
sliceOut K P M c m`. So each slice can be checked by its own kernel evaluation
and the table reassembled from the slice equalities without reducing the grids. -/

namespace Uniform2752InteriorBandMaskSlice
open Uniform2752InteriorBandCore
set_option autoImplicit false

theorem mapM_congr_mem {α β : Type} (f g : α → Option β) :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.mapM f = l.mapM g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mapM_cons]
    rw [h x (List.mem_cons_self ..), mapM_congr_mem f g xs fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem length_gridRow (w a : Nat) : ∀ (n s : Nat), (gridRow w a n s).length = n
  | 0, _ => rfl
  | n + 1, s => by simp [gridRow, length_gridRow w a n]

theorem getD_gridRow (w a : Nat) : ∀ (n s m : Nat), m < n →
    (gridRow w a n s).getD m 0 = if m = 0 then s else s * a ^ m % w
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, s, 0, _ => by simp [gridRow]
  | n + 1, s, m + 1, h => by
    simp only [gridRow, List.getD_cons_succ, Nat.add_one_ne_zero, if_false]
    rw [getD_gridRow w a n _ m (by omega)]
    split
    · subst_vars; simp
    · rw [Nat.mod_mul_mod, Nat.pow_succ, Nat.mul_comm (a ^ m) a, Nat.mul_assoc]

theorem getD_app_left (l l' : List Nat) (i : Nat) (h : i < l.length) :
    (l ++ l').getD i 0 = l.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem getD_app_right (l l' : List Nat) (i : Nat) (h : l.length ≤ i) :
    (l ++ l').getD i 0 = l'.getD (i - l.length) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]

theorem length_gridAll (count w e a : Nat) : ∀ (k s : Nat),
    (gridAll count w e a k s).length = k * count
  | 0, _ => by simp [gridAll]
  | k + 1, s => by
    simp only [gridAll, List.length_append, length_gridRow, length_gridAll count w e a k]
    rw [Nat.succ_mul, Nat.add_comm]

theorem getD_gridAll (count w : Nat) : ∀ (k c m : Nat), c < k → m < count →
    ∀ (e a s : Nat), (gridAll count w e a k s).getD (c * count + m) 0 = term w e a s c m
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | k + 1, 0, m, _, hm => by
    intro e a s
    simp only [gridAll, Nat.zero_mul, Nat.zero_add]
    rw [getD_app_left _ _ _ (by rw [length_gridRow]; exact hm), getD_gridRow _ _ _ _ _ hm]
    unfold term
    split <;> simp_all
  | k + 1, c + 1, m, hc, hm => by
    intro e a s
    simp only [gridAll]
    rw [getD_app_right _ _ _ (by rw [length_gridRow, Nat.succ_mul]; omega)]
    rw [length_gridRow, show (c + 1) * count + m - count = c * count + m by rw [Nat.succ_mul]; omega]
    rw [getD_gridAll count w k c m (by omega) hm]
    unfold term
    split
    · have hc0 : c = 0 := by omega
      have hm0 : m = 0 := by omega
      subst hc0 hm0
      simp
    · simp only [show ¬(c + 1 + m = 0) by omega, if_false]
      rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mod_mul_mod, Nat.pow_succ]
      congr 1
      simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]

theorem getD_vadd : ∀ (x y : List Nat) (i : Nat), (vadd x y).getD i 0 = x.getD i 0 + y.getD i 0
  | x :: xs, y :: ys, 0 => by simp [vadd]
  | x :: xs, y :: ys, i + 1 => by
    simp only [vadd, List.getD_cons_succ]
    exact getD_vadd xs ys i
  | [], ys, i => by simp [vadd]
  | x :: xs, [], i => by simp [vadd]

theorem getD_fold {α : Type} (F : α → List Nat) (i : Nat) : ∀ (l : List α) (g0 : List Nat),
    (l.foldl (fun g x => vadd g (F x)) g0).getD i 0 = l.foldl (fun s x => s + (F x).getD i 0) (g0.getD i 0)
  | [], _ => rfl
  | x :: xs, g0 => by
    simp only [List.foldl_cons]
    rw [getD_fold F i xs, getD_vadd]

/-- The indexed grid lemma: `masks` is the table of its slices. -/
theorem masks_eq (K : Consts) (P : Profiles) (M : MaskIn) :
    masks K P M = (List.range M.k).mapM fun c =>
      (List.range (if M.support ≠ 0 then K.small else 1)).mapM fun m => sliceOut K P M c m := by
  simp only [masks, sliceOut]
  apply mapM_congr_mem
  intro c hc
  apply mapM_congr_mem
  intro m hm
  rw [List.mem_range] at hc hm
  simp only [sliceRaw, stride, List.map_map, Function.comp_def, getD_fold, List.getD_nil,
    getD_gridAll _ _ _ c m hc hm]
  rfl

end Uniform2752InteriorBandMaskSlice
