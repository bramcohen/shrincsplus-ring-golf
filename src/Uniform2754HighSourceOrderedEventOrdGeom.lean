import Uniform2754HighSourceOrderedEventOrdEarly2
/-!
Geometry of the doubling path (amine).  Built and axiom-checked (standard axioms only).  No `sorry`.  Additive, new names.
Imports `OrdEarly2` (`DescOf`, `desc_date_le`).  Hypotheses as `row_gc_le`: `path (a+1) = step (path a) (bit a)`,
`roots 0 = empty`, `roots (a+1) ⊆ {rt path bit a}`.

Coordinates are `zc : Site → ZMod 2049`; `DescOf t x (s, y)` says `y` at date `s` is reached from `x` at date `t` by kid steps.
* B1 `desc_block` : `DescOf t x (s, y)` gives `j < 2^(s-t)` with `zc y = 2^(s-t) * zc x + j`; `block_inj` : for `k <= 11` distinct
  `j < 2^k` give distinct sites.
* B2 `root_desc_block` : a descendant at date `s` of a root of date `t > t0` lies in the dyadic block of `path t0`
  (`zc y = 2^(s-t0) * zc (path t0) + j`, `j < 2^(s-t0)`); `roots_close` : two sites at date `s` descended from roots of dates
  `>= s - k` have offsets `j, j' < 2^(k+1)` in one common block, so they differ by less than `2^(k+1)`.
* B3 `antipodal_lineage` : an antipodal pair `(y, sh y)` at any date `s`, descended from roots of dates `t1`, `t2`, has
  `10 <= max (s - t1) (s - t2)`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
open Finset
open scoped Classical
noncomputable section
set_option linter.constructorNameAsVariable false

theorem DescOf.trans {t : ℕ} {x : Site} {p q : Pin} (h1 : DescOf t x p) (h2 : DescOf p.1 p.2 q) :
    DescOf t x q := by
  revert h2
  induction h1 with
  | refl t x => intro h2; exact h2
  | step t x c p hc h ih => intro h2; exact DescOf.step t x c q hc (ih h2)

/-! ### B1: the block of a descendant -/

theorem desc_block {t : ℕ} {x : Site} {p : Pin} (h : DescOf t x p) :
    ∃ j : ℕ, j < 2 ^ (p.1 - t) ∧ zc p.2 = 2 ^ (p.1 - t) * zc x + (j : ZMod 2049) := by
  induction h with
  | refl t x => refine ⟨0, ?_, ?_⟩ <;> simp
  | step t x c p hc h ih =>
    obtain ⟨j, hj, hz⟩ := ih
    obtain ⟨x', hx', b, hb⟩ := (mem_kids _ _).1 hc
    have hxx : x' = x := Finset.mem_singleton.mp hx'
    subst hxx
    have hle := desc_date_le h
    obtain ⟨k, hk⟩ : ∃ k, p.1 = t + 1 + k := ⟨p.1 - (t + 1), by omega⟩
    have e1 : p.1 - (t + 1) = k := by omega
    have e2 : p.1 - t = k + 1 := by omega
    rw [e1] at hj hz
    rw [e2]
    have hu : b.toNat ≤ 1 := Bool.toNat_le b
    have hmul : 2 ^ k * b.toNat ≤ 2 ^ k * 1 := Nat.mul_le_mul_left _ hu
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    refine ⟨2 ^ k * b.toNat + j, by omega, ?_⟩
    rw [hz, ← hb, step_zc]
    push_cast
    ring

theorem block_inj {k : ℕ} (hk : k ≤ 11) {j j' : ℕ} (hj : j < 2 ^ k) (hj' : j' < 2 ^ k) (c : ZMod 2049)
    (h : c + (j : ZMod 2049) = c + (j' : ZMod 2049)) : j = j' := by
  have h1 : (j : ZMod 2049) = (j' : ZMod 2049) := add_left_cancel h
  have hk2 : 2 ^ k ≤ 2048 :=
    calc 2 ^ k ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hk
      _ = 2048 := by norm_num
  have h2 := (ZMod.natCast_eq_natCast_iff' j j' 2049).1 h1
  have e1 : j % 2049 = j := Nat.mod_eq_of_lt (by omega)
  have e2 : j' % 2049 = j' := Nat.mod_eq_of_lt (by omega)
  omega

/-! ### B2: roots sit in the dyadic blocks of the path -/

theorem desc_path (path : ℕ → Site) (bit : ℕ → Bool)
    (hp : ∀ a, path (a + 1) = step (path a) (bit a)) (t0 : ℕ) :
    ∀ n : ℕ, DescOf t0 (path t0) (t0 + n, path (t0 + n)) := by
  intro n
  induction n with
  | zero => exact DescOf.refl t0 (path t0)
  | succ n ih =>
    have hc : path (t0 + n + 1) ∈ kids {path (t0 + n)} :=
      (mem_kids _ _).2 ⟨path (t0 + n), Finset.mem_singleton_self _, bit (t0 + n), (hp _).symm⟩
    have hs : DescOf (t0 + n) (path (t0 + n)) (t0 + n + 1, path (t0 + n + 1)) :=
      DescOf.step (t0 + n) (path (t0 + n)) (path (t0 + n + 1)) _ hc
        (DescOf.refl (t0 + n + 1) (path (t0 + n + 1)))
    exact ih.trans hs

theorem root_desc_block (roots : ℕ → Finset Site) (path : ℕ → Site) (bit : ℕ → Bool)
    (hp : ∀ a, path (a + 1) = step (path a) (bit a)) (hr0 : roots 0 = ∅)
    (hrs : ∀ a, roots (a + 1) ⊆ {rt path bit a})
    {t0 t s : ℕ} {x y : Site} (hx : x ∈ roots t) (ht : t0 < t) (h : DescOf t x (s, y)) :
    ∃ j : ℕ, j < 2 ^ (s - t0) ∧ zc y = 2 ^ (s - t0) * zc (path t0) + (j : ZMod 2049) := by
  cases t with
  | zero => rw [hr0] at hx; exact absurd hx (Finset.notMem_empty x)
  | succ a =>
    have hxr : x = rt path bit a := Finset.mem_singleton.mp (hrs a hx)
    subst hxr
    have hc : rt path bit a ∈ kids {path a} :=
      (mem_kids _ _).2 ⟨path a, Finset.mem_singleton_self _, !bit a, rfl⟩
    have h1 : DescOf a (path a) (s, y) := DescOf.step a (path a) (rt path bit a) _ hc h
    obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le (show t0 ≤ a by omega)
    subst hn
    have h0 := desc_path path bit hp t0 n
    have hall : DescOf t0 (path t0) (s, y) := h0.trans h1
    obtain ⟨j, hj, hz⟩ := desc_block hall
    exact ⟨j, hj, hz⟩

theorem roots_close (roots : ℕ → Finset Site) (path : ℕ → Site) (bit : ℕ → Bool)
    (hp : ∀ a, path (a + 1) = step (path a) (bit a)) (hr0 : roots 0 = ∅)
    (hrs : ∀ a, roots (a + 1) ⊆ {rt path bit a})
    {s k t t' : ℕ} {x x' y y' : Site} (hx : x ∈ roots t) (hx' : x' ∈ roots t')
    (hk : s ≤ t + k) (hk' : s ≤ t' + k) (h : DescOf t x (s, y)) (h' : DescOf t' x' (s, y')) :
    ∃ c : ZMod 2049, ∃ j j' : ℕ, j < 2 ^ (k + 1) ∧ j' < 2 ^ (k + 1) ∧
      zc y = c + (j : ZMod 2049) ∧ zc y' = c + (j' : ZMod 2049) := by
  have ht1 : 0 < t := Nat.pos_of_ne_zero (by
    rintro rfl; rw [hr0] at hx; exact absurd hx (Finset.notMem_empty x))
  have ht1' : 0 < t' := Nat.pos_of_ne_zero (by
    rintro rfl; rw [hr0] at hx'; exact absurd hx' (Finset.notMem_empty x'))
  obtain ⟨j, hj, hz⟩ := root_desc_block roots path bit hp hr0 hrs (t0 := s - (k + 1)) hx
    (by omega) h
  obtain ⟨j', hj', hz'⟩ := root_desc_block roots path bit hp hr0 hrs (t0 := s - (k + 1)) hx'
    (by omega) h'
  have hpw : 2 ^ (s - (s - (k + 1))) ≤ 2 ^ (k + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  exact ⟨2 ^ (s - (s - (k + 1))) * zc (path (s - (k + 1))), j, j', by omega, by omega, hz, hz'⟩

/-! ### B3: an antipodal pair needs a lineage of length at least 10 -/

theorem antipodal_lineage (roots : ℕ → Finset Site) (path : ℕ → Site) (bit : ℕ → Bool)
    (hp : ∀ a, path (a + 1) = step (path a) (bit a)) (hr0 : roots 0 = ∅)
    (hrs : ∀ a, roots (a + 1) ⊆ {rt path bit a})
    {s t1 t2 : ℕ} {x1 x2 y : Site} (hx1 : x1 ∈ roots t1) (hx2 : x2 ∈ roots t2)
    (h1 : DescOf t1 x1 (s, y)) (h2 : DescOf t2 x2 (s, sh y)) :
    10 ≤ max (s - t1) (s - t2) := by
  by_contra hlt
  have hlt' : max (s - t1) (s - t2) < 10 := by omega
  have ha : s - t1 < 10 := lt_of_le_of_lt (le_max_left _ _) hlt'
  have hb : s - t2 < 10 := lt_of_le_of_lt (le_max_right _ _) hlt'
  obtain ⟨c, j, j', hj, hj', hz, hz'⟩ := roots_close roots path bit hp hr0 hrs (k := 9) hx1 hx2
    (by omega) (by omega) h1 h2
  have hsh := sh_zc y
  have e : (j' : ZMod 2049) = ((j + 1024 : ℕ) : ZMod 2049) := by
    push_cast
    linear_combination hsh + hz - hz'
  have h3 := (ZMod.natCast_eq_natCast_iff' j' (j + 1024) 2049).1 e
  have h10 : 2 ^ (9 + 1) = 1024 := by norm_num
  rw [h10] at hj hj'
  omega

#print axioms desc_block
#print axioms root_desc_block
#print axioms antipodal_lineage
end
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
