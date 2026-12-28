import Uniform2752InteriorFoldCover
import Alias29ContactsMarkDistinct

/-!
# The near site of the first markers (First Lemma 1a, A/D/O part)

InteriorFold plan §3 and First §3, *Collisions with the later schedule*
(`docs/reduction/Uniform2754WorkerThreeEarlyFirst.md`, Lemma 1a).  Work in the first frame at the
failure date `j`: site `Sibling w j`, reversed iff `b_j = 0` (`frame`, as `firstFrame`).  The
oriented turn after `j` at age `i` is `c_i = [b_{j+1+i} = b_j]` (`ob`).  At age `i` (date
`j+1+i`) the target sits at coordinate `z_i`, with `z_0 = 1` and `z_{i+1} = 2 z_i + c_i` (`zc`,
`tgt_at`), so `2^i ≤ z_i < 2^{i+1}`.  The contact sites of the later schedule sit at

* `A_{j+1+i} = w + 1024 + b`: coordinate `1024 + z_i + c_i` (`A_at`);
* `D_{j+1+i} = w + 1024 + (1-b)`: coordinate `1024 + z_i + 1 - c_i` (`D_at`);
* `O` of slot `j+1+i`, at age `i+1`: coordinate `1024 + z_{i+1} - 1` if `c_i = 1`, else
  `1024 + z_{i+1} + 2` (`O_at`).

A first marker at age `i` sits at `1024 + x` with `0 ≤ x ≤ 2^i`, and the contacts above sit at
`1024 + [2^i, 2^{i+1}+2]`, so only the near boundary `x = 2^i` can be shared (`first_A`,
`first_D`, `first_O`).  The near marker sits at coordinate `1024 + 2^i`.  Hence, through age
eight:

* `near_A`: the near site is `A` iff `c_0 = … = c_i = 0`;
* `near_D`: it is `D` iff `c_0 = … = c_{i-1} = 0` and `c_i = 1`;
* `near_O`: at age `i+1` it is `O` of slot `j+1+i` iff `c_0 = … = c_{i-1} = 0` and `c_i = 1`.

So at a fixed near age the contact sharing the near site is determined by the oriented turns: the
first `1` at place `f` (from `1`) gives `D` when `f = z+1` and `O` when `f = z`; all zeros give
`A` (Lemma 1a).  The `X` boundaries for `f ≤ z-1` are not treated here.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Near
open Finset Cover
noncomputable section
set_option autoImplicit false

variable (w : Path) (j : ℕ)

/-- The first frame at `j`. -/
def frame : FrameOf := ⟨Sibling w j, !(w.dir j)⟩

/-- The oriented turn at age `i`. -/
def ob (i : ℕ) : Bool := decide (w.dir (j+1+i) = w.dir j)

theorem turn_ob (i : ℕ) : (frame w j).turnBit (ob w j i) = w.dir (j+1+i) := by
  unfold FrameOf.turnBit frame ob
  cases w.dir j <;> cases w.dir (j+1+i) <;> rfl

/-- The target's coordinate at age `i`. -/
def zc : ℕ → ℤ
  | 0 => 1
  | i+1 => 2 * zc i + (ob w j i).toNat

theorem zc_bounds (i : ℕ) : 2^i ≤ zc w j i ∧ zc w j i < 2^(i+1) := by
  induction i with
  | zero => simp [zc]
  | succ i ih =>
    have := Bool.toNat_le (ob w j i)
    simp only [zc, pow_succ]
    constructor <;> push_cast <;> omega

theorem zc_low (i : ℕ) : zc w j i = 2^i ↔ ∀ l < i, ob w j l = false := by
  induction i with
  | zero => simp [zc]
  | succ i ih =>
    have b := zc_bounds w j i
    have := Bool.toNat_le (ob w j i)
    simp only [zc, pow_succ]
    constructor
    · intro e l hl
      have h1 : zc w j i = 2^i := by
        cases h : ob w j i <;> simp [h] at e <;> omega
      have h2 : ob w j i = false := by
        cases h : ob w j i
        · rfl
        · simp [h] at e; omega
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl | rfl
      · exact ih.mp h1 l hl
      · exact h2
    · intro h
      rw [ih.mpr (fun l hl => h l (by omega)), h i (by omega)]
      simp; ring

theorem tgt_at (i : ℕ) : (frame w j).atSite i (w.site (j+1+i)) (zc w j i) := by
  induction i with
  | zero =>
    have e : w.site (j+1+0) = step (w.site j) (w.dir j) := w.follows j
    rw [e]
    unfold FrameOf.atSite frame Sibling
    have := (w.site j).isLt
    cases h : w.dir j <;>
      simp only [Geometry.orient, Geometry.same, Geometry.size, step, zc, Bool.not_false,
        Bool.not_true, if_true, if_false, Bool.false_eq_true, Bool.toNat_true, Bool.toNat_false,
        pow_zero] <;> push_cast <;> omega
  | succ i ih =>
    have e : w.site (j+1+(i+1)) = step (w.site (j+1+i)) ((frame w j).turnBit (ob w j i)) := by
      rw [turn_ob, show j+1+(i+1) = (j+1+i)+1 by ring]
      exact w.follows _
    rw [e]
    exact (frame w j).stepSite ih (ob w j i)

/-- A coordinate may be changed modulo 2049. -/
theorem at_congr {f : FrameOf} {i : ℕ} {y : Site} {z z' : ℤ} (h : f.atSite i y z)
    (e : Geometry.same z z') : f.atSite i y z' := Eq.trans h e

/-- A site displaced by `d` sits at the coordinate displaced by `±d`. -/
theorem shift {f : FrameOf} {i : ℕ} {y y' : Site} {z d : ℤ} (hy : f.atSite i y z)
    (e : Geometry.same ((y'.val : ℕ) : ℤ) (((y.val : ℕ) : ℤ) + d)) :
    f.atSite i y' (z + if f.reverse then -d else d) := by
  unfold FrameOf.atSite at *
  unfold Geometry.same Geometry.orient at *
  cases h : f.reverse <;> simp only [h, if_true, if_false, Bool.false_eq_true] at hy ⊢ <;> omega

/-- `A_t = w_t + 1024 + b_t`. -/
def siteA (t : ℕ) : Site := ⟨((w.site t).val + 1024 + (w.dir t).toNat) % 2049, Nat.mod_lt _ (by decide)⟩

theorem A_at (i : ℕ) :
    (frame w j).atSite i (siteA w (j+1+i)) (1024 + zc w j i + (ob w j i).toNat) := by
  have e : Geometry.same (((siteA w (j+1+i)).val : ℕ) : ℤ)
      ((((w.site (j+1+i)).val : ℕ) : ℤ) + (1024 + (w.dir (j+1+i)).toNat)) := by
    unfold siteA Geometry.same
    push_cast
    omega
  refine at_congr (shift (tgt_at w j i) e) ?_
  unfold frame ob Geometry.same
  cases w.dir j <;> cases w.dir (j+1+i) <;> simp <;> omega

theorem D_at (i : ℕ) :
    (frame w j).atSite i (siteD w (j+1+i)) (1024 + zc w j i + 1 - (ob w j i).toNat) := by
  have e : Geometry.same (((siteD w (j+1+i)).val : ℕ) : ℤ)
      ((((w.site (j+1+i)).val : ℕ) : ℤ) + (1024 + (!(w.dir (j+1+i))).toNat)) := by
    unfold siteD otherPar Geometry.same
    push_cast
    omega
  refine at_congr (shift (tgt_at w j i) e) ?_
  unfold frame ob Geometry.same
  cases w.dir j <;> cases w.dir (j+1+i) <;> simp <;> omega

theorem O_at (i : ℕ) :
    (frame w j).atSite (i+1) (siteO w (j+1+i))
      (1024 + zc w j (i+1) + (if ob w j i then -1 else 2)) := by
  have hn : w.site (j+1+(i+1)) = step (w.site (j+1+i)) (w.dir (j+1+i)) := by
    rw [show j+1+(i+1) = (j+1+i)+1 by ring]
    exact w.follows _
  have e : Geometry.same (((siteO w (j+1+i)).val : ℕ) : ℤ)
      ((((w.site (j+1+(i+1))).val : ℕ) : ℤ) + (1026 - 3 * (w.dir (j+1+i)).toNat)) := by
    rw [hn]
    unfold siteO otherPar Sibling Geometry.same
    simp only [step]
    cases w.dir (j+1+i) <;>
      simp only [Bool.not_true, Bool.not_false, Bool.toNat_true, Bool.toNat_false] <;>
      push_cast <;> omega
  refine at_congr (shift (tgt_at w j (i+1)) e) ?_
  unfold frame ob Geometry.same
  cases w.dir j <;> cases w.dir (j+1+i) <;> simp <;> omega

/-- Two coordinates of one site agree modulo 2049. -/
theorem coord_same {i : ℕ} {y : Site} {a b : ℤ} (u : (frame w j).atSite i y a)
    (v : (frame w j).atSite i y b) : Geometry.same a b :=
  Eq.trans (Eq.symm u) v

theorem pow_facts (i : ℕ) (hi : i ≤ 8) : ∃ P : ℤ, (2:ℤ)^i = P ∧ (2:ℤ)^(i+1) = 2 * P ∧
    1 ≤ P ∧ P ≤ 256 := by
  refine ⟨_, rfl, by rw [pow_succ]; ring, one_le_pow₀ (by norm_num), ?_⟩
  calc (2:ℤ)^i ≤ 2^8 := pow_le_pow_right₀ (by norm_num) hi
    _ = 256 := by norm_num

theorem near_A (i : ℕ) (hi : i ≤ 8) (y : Site) (hy : (frame w j).atSite i y (1024 + 2^i)) :
    y = siteA w (j+1+i) ↔ ∀ l ≤ i, ob w j l = false := by
  obtain ⟨P, hP, h2, p1, p2⟩ := pow_facts i hi
  have b := zc_bounds w j i
  rw [hP, h2] at b
  have c := Bool.toNat_le (ob w j i)
  constructor
  · rintro rfl
    have s := coord_same w j hy (A_at w j i)
    unfold Geometry.same at s
    rw [hP] at s
    have e : zc w j i + (ob w j i).toNat = P := by omega
    have z : zc w j i = 2^i := by rw [hP]; omega
    have o : ob w j i = false := by
      cases h : ob w j i
      · rfl
      · rw [h] at e; simp at e; omega
    intro l hl
    rcases Nat.lt_or_eq_of_le hl with hl | rfl
    · exact (zc_low w j i).mp z l hl
    · exact o
  · intro h
    have z := (zc_low w j i).mpr (fun l hl => h l hl.le)
    have o := h i le_rfl
    have a := A_at w j i
    rw [z, o] at a
    exact (frame w j).siteUnique hy (by simpa using a)

theorem near_D (i : ℕ) (hi : i ≤ 8) (y : Site) (hy : (frame w j).atSite i y (1024 + 2^i)) :
    y = siteD w (j+1+i) ↔ (∀ l < i, ob w j l = false) ∧ ob w j i = true := by
  obtain ⟨P, hP, h2, p1, p2⟩ := pow_facts i hi
  have b := zc_bounds w j i
  rw [hP, h2] at b
  have c := Bool.toNat_le (ob w j i)
  constructor
  · rintro rfl
    have s := coord_same w j hy (D_at w j i)
    unfold Geometry.same at s
    rw [hP] at s
    have e : zc w j i + 1 - (ob w j i).toNat = P := by omega
    have o : ob w j i = true := by
      cases h : ob w j i
      · rw [h] at e; simp at e; omega
      · rfl
    rw [o] at e
    simp at e
    have z : zc w j i = 2^i := by rw [hP]; omega
    exact ⟨(zc_low w j i).mp z, o⟩
  · rintro ⟨h, o⟩
    have z := (zc_low w j i).mpr h
    have a := D_at w j i
    rw [z, o] at a
    exact (frame w j).siteUnique hy (by simpa using a)

theorem O_core (Z P : ℤ) (c : Bool) (b1 : P ≤ Z) (b2 : Z < 2 * P) (p3 : P ≤ 128)
    (s : (1024 + 2 * P) % 2049 = (1024 + (2 * Z + (c.toNat : ℤ)) + if c then -1 else 2) % 2049) :
    Z = P ∧ c = true := by
  have h1 : (1024 + 2 * P) % 2049 = 1024 + 2 * P := Int.emod_eq_of_lt (by linarith) (by linarith)
  cases c
  · exfalso
    have e : (1024 + (2 * Z + ((false.toNat : ℕ) : ℤ)) + if false = true then -1 else 2) =
        1024 + 2 * Z + 2 := by simp
    rw [e] at s
    have h2 : (1024 + 2 * Z + 2) % 2049 = 1024 + 2 * Z + 2 :=
      Int.emod_eq_of_lt (by linarith) (by linarith)
    rw [h1, h2] at s
    linarith
  · have e : (1024 + (2 * Z + ((true.toNat : ℕ) : ℤ)) + if true = true then -1 else 2) =
        1024 + 2 * Z := by simp; ring
    rw [e] at s
    have h2 : (1024 + 2 * Z) % 2049 = 1024 + 2 * Z := Int.emod_eq_of_lt (by linarith) (by linarith)
    rw [h1, h2] at s
    exact ⟨by linarith, rfl⟩

theorem near_O (i : ℕ) (hi : i + 1 ≤ 8) (y : Site)
    (hy : (frame w j).atSite (i+1) y (1024 + 2^(i+1))) :
    y = siteO w (j+1+i) ↔ (∀ l < i, ob w j l = false) ∧ ob w j i = true := by
  obtain ⟨P, hP, h2, p1, -⟩ := pow_facts i (by omega)
  have p3 : P ≤ 128 := by
    rw [← hP]
    calc (2:ℤ)^i ≤ 2^7 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 128 := by norm_num
  have b := zc_bounds w j i
  rw [hP, h2] at b
  have zs : zc w j (i+1) = 2 * zc w j i + (ob w j i).toNat := rfl
  constructor
  · intro e
    rw [e] at hy
    have s := coord_same w j hy (O_at w j i)
    unfold Geometry.same at s
    rw [h2, zs] at s
    obtain ⟨z, o⟩ := O_core _ _ _ b.1 b.2 p3 s
    exact ⟨(zc_low w j i).mp (by rw [hP, z]), o⟩
  · rintro ⟨h, o⟩
    have z := (zc_low w j i).mpr h
    have a := O_at w j i
    rw [zs, z, o] at a
    refine (frame w j).siteUnique hy (at_congr a ?_)
    unfold Geometry.same
    rw [hP, h2]
    simp only [Bool.toNat_true, Nat.cast_one, ↓reduceIte]
    ring_nf

/-- At most one of `A`, `D` at an age is the near site; and `O` at age `i+1` is the near site only
when `D` at age `i` is. -/
theorem near_exclusive (i : ℕ) (hi : i ≤ 8) (y : Site) (hy : (frame w j).atSite i y (1024 + 2^i)) :
    ¬ (y = siteA w (j+1+i) ∧ y = siteD w (j+1+i)) := by
  rintro ⟨a, d⟩
  have h1 := (near_A w j i hi y hy).mp a i le_rfl
  have h2 := ((near_D w j i hi y hy).mp d).2
  rw [h1] at h2
  exact Bool.false_ne_true h2

/-- Equal residues of two coordinates in `[0, 2049)` are equal. -/
theorem same_eq {a b : ℤ} (a0 : 0 ≤ a) (a1 : a < 2049) (b0 : 0 ≤ b) (b1 : b < 2049)
    (s : Geometry.same a b) : a = b := by
  unfold Geometry.same at s
  rwa [Int.emod_eq_of_lt a0 a1, Int.emod_eq_of_lt b0 b1] at s

/-- Only the near boundary of the first markers can be `A`. -/
theorem first_A (i : ℕ) (hi : i ≤ 8) (x : ℤ) (x0 : 0 ≤ x) (x1 : x ≤ 2^i) (y : Site)
    (hy : (frame w j).atSite i y (1024 + x)) (e : y = siteA w (j+1+i)) : x = 2^i := by
  obtain ⟨P, hP, h2, p1, p2⟩ := pow_facts i hi
  have b := zc_bounds w j i
  rw [hP, h2] at b
  rw [hP] at x1 ⊢
  have c := Bool.toNat_le (ob w j i)
  have c0 : (0 : ℤ) ≤ (ob w j i).toNat := by positivity
  have c1 : ((ob w j i).toNat : ℤ) ≤ 1 := by exact_mod_cast c
  rw [e] at hy
  have s := same_eq (by linarith) (by linarith) (by linarith) (by linarith)
    (coord_same w j hy (A_at w j i))
  linarith

/-- Only the near boundary of the first markers can be `D`. -/
theorem first_D (i : ℕ) (hi : i ≤ 8) (x : ℤ) (x0 : 0 ≤ x) (x1 : x ≤ 2^i) (y : Site)
    (hy : (frame w j).atSite i y (1024 + x)) (e : y = siteD w (j+1+i)) : x = 2^i := by
  obtain ⟨P, hP, h2, p1, p2⟩ := pow_facts i hi
  have b := zc_bounds w j i
  rw [hP, h2] at b
  rw [hP] at x1 ⊢
  have c := Bool.toNat_le (ob w j i)
  have c0 : (0 : ℤ) ≤ (ob w j i).toNat := by positivity
  have c1 : ((ob w j i).toNat : ℤ) ≤ 1 := by exact_mod_cast c
  rw [e] at hy
  have s := same_eq (by linarith) (by linarith) (by linarith) (by linarith)
    (coord_same w j hy (D_at w j i))
  linarith

/-- Only the near boundary of the first markers can be `O`. -/
theorem first_O (i : ℕ) (hi : i + 1 ≤ 8) (x : ℤ) (x0 : 0 ≤ x) (x1 : x ≤ 2^(i+1)) (y : Site)
    (hy : (frame w j).atSite (i+1) y (1024 + x)) (e : y = siteO w (j+1+i)) : x = 2^(i+1) := by
  obtain ⟨P, hP, h2, p1, -⟩ := pow_facts i (by omega)
  have p3 : P ≤ 128 := by
    rw [← hP]
    calc (2:ℤ)^i ≤ 2^7 := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = 128 := by norm_num
  have b := zc_bounds w j i
  rw [hP, h2] at b
  rw [h2] at x1 ⊢
  have zs : zc w j (i+1) = 2 * zc w j i + (ob w j i).toNat := rfl
  rw [e] at hy
  have s := coord_same w j hy (O_at w j i)
  rw [zs] at s
  cases h : ob w j i
  · have t : (1024 + (2 * zc w j i + (((false.toNat : ℕ)) : ℤ)) + if false = true then -1 else 2) =
        1024 + 2 * zc w j i + 2 := by simp
    rw [h, t] at s
    have := same_eq (by linarith) (by linarith) (by linarith) (by linarith) s
    linarith
  · have t : (1024 + (2 * zc w j i + (((true.toNat : ℕ)) : ℤ)) + if true = true then -1 else 2) =
        1024 + 2 * zc w j i := by simp; ring
    rw [h, t] at s
    have := same_eq (by linarith) (by linarith) (by linarith) (by linarith) s
    linarith

#print axioms near_A
#print axioms near_D
#print axioms near_O
#print axioms near_exclusive
#print axioms first_A
#print axioms first_D
#print axioms first_O

end
end Short2755.Primary.RootGame.Alias29.Contacts.Near
