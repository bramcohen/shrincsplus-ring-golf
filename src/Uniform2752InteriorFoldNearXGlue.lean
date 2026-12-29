import Uniform2752InteriorFoldNearX

/-!
# Glue for the X positions: first markers, markers as entries, and `O`

Three short lemmas to wire `Uniform2752InteriorFoldNearX` into the schedule (First Lemma 1a).

* `first_X`, the analogue of `first_A`, `first_D`, `first_O`: among the first markers
  `1024 + [0, 2^i]`, only the near boundary `x = 2^i` can be an X position of a later slot
  (`i = g+2+h ≤ 8`).
* `marker_entry`: in any frame `f`, a site at `1024 + m` with `0 ≤ m ≤ 2^h` (`h ≤ 10`) enters the
  subtree of `f.site` at depth `h`.  It is the other parent of the subtree site at `k = m`
  (`c = false`) when `m < 2^h`, and at `k = 2^h − 1` (`c = true`) when `m = 2^h`.  Its child is
  that site's `turnBit c` child.  `desc_coord` and `desc_range` are the subtree coordinates in
  any frame.
* `near_X_not_O`: the near site is never both an X position at age `g+2+h` and `O` at date
  `j+1+(g+1+h)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Near
open Finset Cover
noncomputable section
set_option autoImplicit false

/-- Every coordinate of the subtree at depth `h` is a site of it, in any frame. -/
theorem desc_coord (f : FrameOf) : ∀ (h : ℕ) (k : ℤ), 0 ≤ k → k < 2^h →
    ∃ P, Desc f.site h P ∧ f.atSite h P k
  | 0, k, k0, k1 => by
    have : k = 0 := by norm_num at k1; omega
    subst this
    exact ⟨f.site, rfl, f.zeroSite⟩
  | h+1, k, k0, k1 => by
    rw [pow_succ] at k1
    obtain ⟨P, dP, hP⟩ := desc_coord f h (k / 2) (by omega) (by omega)
    let c : Bool := decide (k % 2 = 1)
    have cv : (c.toNat : ℤ) = k % 2 := by
      by_cases e : k % 2 = 1
      · simp [c, e]
      · have : k % 2 = 0 := by omega
        simp [c, this]
    refine ⟨step P (f.turnBit c), ⟨P, f.turnBit c, dP, rfl⟩, ?_⟩
    refine at_congr (f.stepSite hP c) ?_
    unfold Geometry.same
    rw [cv, show 2 * (k / 2) + k % 2 = k by omega]

/-- The subtree at depth `h` sits at `[0, 2^h)`, in any frame. -/
theorem desc_range (f : FrameOf) : ∀ (h : ℕ) (y : Site), Desc f.site h y →
    ∃ m : ℤ, 0 ≤ m ∧ m < 2^h ∧ f.atSite h y m
  | 0, y, d => by
    have e : y = f.site := d
    subst e
    exact ⟨0, le_rfl, by norm_num, f.zeroSite⟩
  | h+1, y, d => by
    obtain ⟨x, b, dx, rfl⟩ := d
    obtain ⟨m, m0, m1, hx⟩ := desc_range f h x dx
    have s := f.stepSite hx (f.turnBit b)
    rw [turnBit_turnBit] at s
    have c1 : ((f.turnBit b).toNat : ℤ) ≤ 1 := by exact_mod_cast Bool.toNat_le _
    have c0 : (0 : ℤ) ≤ (f.turnBit b).toNat := by positivity
    refine ⟨2*m + (f.turnBit b).toNat, by linarith, ?_, s⟩
    rw [pow_succ]; omega

/-- A marker at `1024 + m`, `0 ≤ m ≤ 2^h`, enters the subtree of the frame's site at depth `h`. -/
theorem marker_entry (f : FrameOf) (h : ℕ) (hh : h ≤ 10) (m : ℤ) (m0 : 0 ≤ m) (m1 : m ≤ 2^h)
    (x : Site) (hx : f.atSite h x (1024 + m)) : Entry f.site h x := by
  have p10 : (2:ℤ)^h ≤ 1024 := by
    calc (2:ℤ)^h ≤ 2^10 := pow_le_pow_right₀ (by norm_num) hh
      _ = 1024 := by norm_num
  have p1 : (1:ℤ) ≤ 2^h := one_le_pow₀ (by norm_num)
  obtain ⟨k, c, k0, k1, kc⟩ : ∃ (k : ℤ) (c : Bool), 0 ≤ k ∧ k < 2^h ∧ k + c.toNat = m := by
    by_cases lt : m < 2^h
    · exact ⟨m, false, m0, lt, by simp⟩
    · exact ⟨2^h - 1, true, by linarith, by linarith, by simp; linarith⟩
  obtain ⟨P, dP, hP⟩ := desc_coord f h k k0 k1
  let d := f.turnBit c
  have xs : step (otherPar P d) (!d) = step P d := step_otherPar _ _
  have o := f.otherSite hP c (!d) (otherPar_ne _ _) xs
  rw [kc] at o
  have xe : otherPar P d = x := f.siteUnique o hx
  rw [← xe]
  refine ⟨?_, !d, step P d, ⟨P, d, dP, rfl⟩, xs⟩
  intro dx
  obtain ⟨m', m0', m1', hx'⟩ := desc_range f h _ dx
  have s : Geometry.same m' (1024 + m) := Eq.trans (Eq.symm hx') o
  have := same_eq m0' (by linarith) (by linarith) (by linarith) s
  linarith

variable (w : Path) (j : ℕ)

/-- First Lemma 1a: among the first markers only the near boundary is an X position. -/
theorem first_X (g h : ℕ) (hi : g + 2 + h ≤ 8) (x : ℤ) (x0 : 0 ≤ x) (x1 : x ≤ 2^(g+2+h))
    (y : Site) (hy : (frame w j).atSite (g+2+h) y (1024 + x))
    (e : Entry (outer w (j+1+g)) h y) : x = 2^(g+2+h) := by
  obtain ⟨m, m0, m1, hm⟩ := X_at w j g h y e
  have b := zc_bounds w j g
  have e4 : (2 : ℤ)^(g+2+h) = 4 * 2^g * 2^h := by rw [pow_add, pow_add]; ring
  have i8 : (2 : ℤ)^(g+2+h) ≤ 256 := by
    calc (2 : ℤ)^(g+2+h) ≤ 2^8 := pow_le_pow_right₀ (by norm_num) hi
      _ = 256 := by norm_num
  have n0 : (0 : ℤ) ≤ ((!(ob w j g)).toNat : ℤ) := by positivity
  have n1 : ((!(ob w j g)).toNat : ℤ) ≤ 1 := by exact_mod_cast Bool.toNat_le _
  have PP : (0 : ℤ) ≤ 2^h := by positivity
  have zc1 : zc w j g + 1 ≤ 2 * 2^g := by
    have := b.2; rw [pow_succ] at this; linarith
  have lo : 4 * 2^g * 2^h ≤ oc w j g * 2^h := by
    unfold oc
    have u1 := mul_le_mul_of_nonneg_right b.1 PP
    have u2 := mul_nonneg n0 PP
    nlinarith
  have hi' : oc w j g * 2^h + 2^h ≤ 2 * (4 * 2^g * 2^h) := by
    unfold oc
    have u1 := mul_le_mul_of_nonneg_right zc1 PP
    have u2 := mul_le_mul_of_nonneg_right n1 PP
    nlinarith
  have s := same_eq (by linarith) (by linarith) (by linarith) (by linarith) (coord_same w j hm hy)
  linarith

/-- The near site is not both an X position at age `g+2+h` and `O` at that date. -/
theorem near_X_not_O (g h : ℕ) (hi : g + 2 + h ≤ 8) (y : Site)
    (hy : (frame w j).atSite (g+2+h) y (1024 + 2^(g+2+h)))
    (x : Entry (outer w (j+1+g)) h y) : y ≠ siteO w (j+1+(g+1+h)) := by
  intro o
  have p := (near_X w j g h hi y hy).mp x
  have hy' : (frame w j).atSite ((g+1+h)+1) y (1024 + 2^((g+1+h)+1)) := by
    rw [show g+1+h+1 = g+2+h by ring]; exact hy
  have q := ((near_O w j (g+1+h) (by omega) y hy').mp o).1 g (by omega)
  rw [p.2] at q
  simp at q

#print axioms desc_coord
#print axioms desc_range
#print axioms marker_entry
#print axioms first_X
#print axioms near_X_not_O
end
end Short2755.Primary.RootGame.Alias29.Contacts.Near
