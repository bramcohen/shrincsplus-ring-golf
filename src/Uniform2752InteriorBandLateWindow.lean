import Uniform2752InteriorBandEndRate
import Uniform2752InteriorBandBasicRate

/-! The last-window subtree has at least one live date.
Its maximum is controlled by the recorded full-window cap. -/
namespace Uniform2752InteriorBandRates
open Short2755.Primary.RootGame.Alias29.Contacts.EndTree
set_option autoImplicit false

theorem drop_vmax (v : List ℕ) (m : ℕ) : vmax (v.drop m) ≤ vmax v := by
  have aux (xs : List ℕ) (a : ℕ) (ha : a ≤ vmax v) (h : ∀ x ∈ xs, x ∈ v) :
      xs.foldl max a ≤ vmax v := by
    induction xs generalizing a with
    | nil => exact ha
    | cons x xs ih =>
      exact ih _ (max_le ha (le_vmax (h x (by simp)))) (fun y hy => h y (by simp [hy]))
  exact aux (v.drop m) 0 (Nat.zero_le _) (fun _ h => List.mem_of_mem_drop h)

theorem window_pair (K : Consts) (I : Inputs) (v : List (List ℕ)) (t f : ℕ)
    (ht : t < 44) :
    window K I v t f =
      site K I v t (t/4) f false :: site K I v (t+1) (t/4) f false ::
      (window K I v t f).drop 2 := by
  have h0 := window_at K I v t f 0 (by split <;> omega)
  have h1 := window_at K I v t f 1 (by split <;> omega)
  have len : 2 ≤ (window K I v t f).length := by
    simp only [window,List.length_map,List.length_range]
    split <;> omega
  generalize window K I v t f = w at *
  cases w with
  | nil => simp at len
  | cons x xs =>
    cases xs with
    | nil => simp at len
    | cons y ys =>
      change x = _ at h0
      change y = _ at h1
      rw [h0,h1]
      rfl

theorem positive_tail {K : Consts} {I : Inputs} (h : Positive K I)
    (v : List (List ℕ)) (t f : ℕ) (after : I.j ≤ t) (late : 36 ≤ t) (ht : t < 44) :
    0 < vmax ((window K I v t f).drop 2) := by
  refine lt_of_lt_of_le ?_ (tail_site K I v t f 0 after (by decide) (by omega))
  apply Nat.pos_of_ne_zero
  rw [h.live]
  have p : 2^10 ≤ 2^(t+2+0) := Nat.pow_le_pow_right (by decide) (by omega)
  have q := Nat.mul_le_mul_right (2^(t+2+0)) h.u
  omega

#print axioms positive_tail
#print axioms window_pair
end Uniform2752InteriorBandRates
