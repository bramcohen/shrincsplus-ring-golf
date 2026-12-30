import SignLogHeapResumeSeek2752
import SignPathDispatch

/-!
The frames a lower route visits (arithmetic for `SignLogHeapChildSlots2752.md`, "What it gives").

For a row `r` below the layer's tip count, put `D = Lower.depth (lower l) r` and
`R = Lower.route (lower l) r`. The frame at route level `j` is
`walk l r j = (2^(D+1) + R) / 2^j`.

* `route_lt`: `R < 2^(D+1)`.
* `walk_top`: the frame at level `D` is a root child, `2 + R / 2^D` with `R / 2^D < 2`.
* `walk_succ`: `walk l r j = 2 * walk l r (j+1) + R / 2^j % 2` for `j ≤ D`.
* `walk_internal`: for `1 ≤ j ≤ D`, `2 ≤ walk l r j < count l / 2` (an internal frame).
* `walk_tip`: `count l / 2 ≤ walk l r 0 < count l` (a tip frame).

The only hypothesis is `r < leaves l` (512, 992, 512), the range of `row p l`.
-/

namespace Alias29.U2752.LogHeap.Logical
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr base)
set_option autoImplicit false

/-- The frame at level `j` of the route of row `r`. -/
def walk (l : Layer) (r j : ℕ) : ℕ :=
  (2 ^ (Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r + 1) +
    Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r) / 2 ^ j

theorem depth_route (l : Layer) {r : ℕ} (hr : r < leaves l) :
    (Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r = 8 ∧
        Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r < 512 ∧
        (count l = 1024 ∨ (count l = 1984 ∧ 480 ≤ Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r))) ∨
      (Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r = 9 ∧
        Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r < 960 ∧ count l = 1984) := by
  cases l
  · simp only [leaves,choose] at hr
    exact .inl ⟨rfl,hr,.inl rfl⟩
  · simp only [leaves,choose] at hr
    by_cases h : r < 960
    · refine .inr ⟨?_,?_,rfl⟩
      · simp only [Signer.Scan.Lower.depth,Signer.Scan.Lower.byLayer,Signer.Scan.Attached.lower,
          if_pos h]
      · simp only [Signer.Scan.Lower.route,Signer.Scan.Lower.byLayer,Signer.Scan.Attached.lower,
          if_pos h]
        exact h
    · refine .inl ⟨?_,?_,.inr ⟨rfl,?_⟩⟩
      · simp only [Signer.Scan.Lower.depth,Signer.Scan.Lower.byLayer,Signer.Scan.Attached.lower,
          if_neg h]
      · simp only [Signer.Scan.Lower.route,Signer.Scan.Lower.byLayer,Signer.Scan.Attached.lower,
          if_neg h]
        omega
      · simp only [Signer.Scan.Lower.route,Signer.Scan.Lower.byLayer,Signer.Scan.Attached.lower,
          if_neg h]
        omega
  · simp only [leaves,choose] at hr
    exact .inl ⟨rfl,hr,.inl rfl⟩

theorem route_lt (l : Layer) {r : ℕ} (hr : r < leaves l) :
    Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r <
      2 ^ (Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r + 1) := by
  rcases depth_route l hr with ⟨d,rt,_⟩ | ⟨d,rt,_⟩ <;> rw [d] <;> omega

theorem walk_top (l : Layer) {r : ℕ} (hr : r < leaves l) :
    walk l r (Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r) =
      2 + Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r /
        2 ^ Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r ∧
    Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r /
        2 ^ Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r < 2 := by
  unfold walk
  rcases depth_route l hr with ⟨d,rt,_⟩ | ⟨d,rt,_⟩ <;> rw [d] <;> omega

theorem walk_succ (l : Layer) (r j : ℕ) :
    walk l r j = 2 * walk l r (j+1) +
      (2 ^ (Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r + 1) +
        Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r) / 2 ^ j % 2 := by
  unfold walk
  rw [show 2 ^ (j+1) = 2 ^ j * 2 from pow_succ 2 j,← Nat.div_div_eq_div_mul]
  omega

theorem walk_bit (l : Layer) {r j : ℕ} (hj : j ≤ Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r) :
    (2 ^ (Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r + 1) +
        Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r) / 2 ^ j % 2 =
      Signer.Scan.Lower.route (Signer.Scan.Attached.lower l) r / 2 ^ j % 2 := by
  obtain ⟨m,hm⟩ : ∃ m, Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r + 1 = j + 1 + m :=
    ⟨_,(Nat.add_sub_cancel' (by omega)).symm⟩
  rw [hm,show 2 ^ (j + 1 + m) = (2 * 2 ^ m) * 2 ^ j by rw [pow_add,pow_succ]; ring,
    Nat.add_comm,Nat.add_mul_div_right _ _ (by positivity)]
  omega

theorem walk_le (l : Layer) (r : ℕ) {i j : ℕ} (h : i ≤ j) : walk l r j ≤ walk l r i := by
  unfold walk
  obtain ⟨m,rfl⟩ : ∃ m, j = i + m := ⟨j - i,by omega⟩
  rw [show 2 ^ (i+m) = 2 ^ i * 2 ^ m from pow_add 2 i m,← Nat.div_div_eq_div_mul]
  exact Nat.div_le_self _ _

theorem walk_internal (l : Layer) {r j : ℕ} (hr : r < leaves l) (lo : 1 ≤ j)
    (hi : j ≤ Signer.Scan.Lower.depth (Signer.Scan.Attached.lower l) r) :
    2 ≤ walk l r j ∧ walk l r j < count l / 2 := by
  have top := (walk_top l hr).1
  have up := walk_le l r hi
  have one := walk_le l r lo
  rw [top] at up
  refine ⟨le_trans (Nat.le_add_right 2 _) up,?_⟩
  refine lt_of_le_of_lt one ?_
  unfold walk
  rcases depth_route l hr with ⟨d,rt,c⟩ | ⟨d,rt,c⟩ <;> rw [d]
  · rcases c with c | ⟨c,_⟩ <;> rw [c] <;> omega
  · rw [c]; omega

theorem walk_tip (l : Layer) {r : ℕ} (hr : r < leaves l) :
    count l / 2 ≤ walk l r 0 ∧ walk l r 0 < count l := by
  unfold walk
  rcases depth_route l hr with ⟨d,rt,c⟩ | ⟨d,rt,c⟩ <;> rw [d]
  · rcases c with c | ⟨c,lo⟩ <;> rw [c] <;> omega
  · rw [c]; omega

end Alias29.U2752.LogHeap.Logical
