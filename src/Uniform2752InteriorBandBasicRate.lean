import Uniform2752InteriorBandRates
import Uniform2752InteriorBandUpperRoot

/-! The directional site computation vanishes exactly before
the first live date. -/
namespace Uniform2752InteriorBandRates
open Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Later
set_option autoImplicit false

theorem basic_spec {u q : ℕ} (hu : 2 ≤ u) (hq : 0 < q) (s : ℕ) :
    0 < (basic u q s).2 ∧ ((basic u q s).1 ≠ 0 ↔ 1024 < u * 2^s) := by
  have hn : 0 < 2^s := by positivity
  have h := Nat.mul_le_mul_right (2^s) hu
  have hits : 0 < (u * 2^s + 2048) / 2049 - 2^s / 2049 := by omega
  have d : 0 < u - 1 := by omega
  unfold basic
  dsimp only
  split
  · simp [show ¬ 1024 < u * 2^s by omega]
  split
  · simp [hq.ne',show 1024 < u * 2^s by omega]
  dsimp only
  exact ⟨by positivity,iff_of_true (by positivity) (by omega)⟩

structure Positive (K : Consts) (I : Inputs) : Prop where
  u : 2 ≤ I.u
  q : 0 < I.q
  scale : 0 < K.u
  alpha : 0 < K.alpha
  direct : ∀ n < 20, 0 < (I.direct.getD n (0,1)).2

variable {K : Consts} {I : Inputs}

theorem Positive.live (h : Positive K I) (sel : List (List ℕ)) (s b f : ℕ) (z : Bool) :
    site K I sel s b f z ≠ 0 ↔ 1024 < I.u * 2^s := by
  obtain ⟨d,eq⟩ := basic_spec h.u h.q s
  rw [← eq]
  unfold site
  dsimp only
  split
  · simp_all
  rename_i ne
  refine iff_of_true ?_ ne
  have a := h.alpha
  have k := h.scale
  have p := Nat.pos_of_ne_zero ne
  have ceil (n d : ℕ) (hn : 0 < n) (hd : 0 < d) : cdiv n d ≠ 0 := by
    have le : n ≤ cdiv n d * d := Fees.ceil_mul n d hd
    intro e
    rw [e,zero_mul] at le
    omega
  split
  · rename_i hs
    have m := h.direct (s-I.j) (by omega)
    apply ceil <;> simp only [radd] <;> positivity
  apply ceil <;> simp only [radd] <;> positivity

#print axioms Positive.live
end Uniform2752InteriorBandRates
