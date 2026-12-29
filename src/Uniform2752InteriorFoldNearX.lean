import Uniform2752InteriorFoldNear

/-!
# The near site and the X intervals of later slots (First Lemma 1a, X part)

First §3, *Collisions with the later schedule* (`docs/reduction/Uniform2754WorkerThreeEarlyFirst.md`,
Lemma 1a), the case `f ≤ z − 1` left open in `Uniform2752InteriorFoldNear`.  Work in the first frame
at `j` as there.

The X positions of slot `j+1+g` at date `s` are the sites from which a helper enters the subtree of
its outer child: sites outside the subtree at `s` with a child inside it at `s+1` (`Entry`).  The
subtree is `Desc R h`, the sites `h` steps below the root `R`.  The root `outer w (j+1+g)` sits at
age `g+2`, at coordinate `oc g = 4 z_g + 3 (1 - c_g)` (`outer_at`), so at age `i = g+2+h` the
subtree is `oc g · 2^h + [0, 2^h)` (`desc_at`) and, by `otherSite`, its entry sites lie at
`1024 + oc g · 2^h + [0, 2^h]` (`X_at`).  With `L = 2^h`, `4L = 2^(i-g-1)` and `z_i` the target
coordinate, `oc g · L = 4L⌊z_i/(4L)⌋ + 3L(1 − (⌊z_i/(2L)⌋ mod 2))`: the interval of Lemma 1a
for slot `j+t`, `t = g+1`.

* `bnd_iff`: the near boundary `2^i` lies in this interval iff `c_0 = … = c_{g-1} = 0` and
  `c_g = 1`, that is iff the first oriented `1` is at place `f = g+1 = t`.
* `near_X`: through age eight, the near site is an X position of slot `j+t` exactly then.
* `near_X_unique`, `near_X_not_A`, `near_X_not_D`: so at most one slot's X interval holds the near
  site, and never together with `A` or `D` at that age.
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Near
open Finset Cover
noncomputable section
set_option autoImplicit false

/-- The sites `h` steps below `R`. -/
def Desc (R : Site) : ℕ → Site → Prop
  | 0, y => y = R
  | h+1, y => ∃ x b, Desc R h x ∧ step x b = y

/-- Entry sites at depth `h`: outside the subtree, with a child in it one step later. -/
def Entry (R : Site) (h : ℕ) (x : Site) : Prop :=
  ¬ Desc R h x ∧ ∃ b y, Desc R (h+1) y ∧ step x b = y

theorem turnBit_not (f : FrameOf) (c : Bool) : f.turnBit (!c) = !(f.turnBit c) := by
  unfold FrameOf.turnBit; cases f.reverse <;> rfl

theorem turnBit_turnBit (f : FrameOf) (c : Bool) : f.turnBit (f.turnBit c) = c := by
  unfold FrameOf.turnBit; cases f.reverse <;> cases c <;> rfl

theorem step_otherPar (z : Site) (d : Bool) : step (otherPar z d) (!d) = step z d := by
  apply Fin.ext
  have := z.isLt
  cases d <;> simp only [step, otherPar, Bool.not_false, Bool.not_true, Bool.toNat_true,
    Bool.toNat_false] <;> omega

theorem otherPar_ne (z : Site) (d : Bool) : otherPar z d ≠ z := by
  intro e
  have v := congrArg Fin.val e
  have := z.isLt
  cases d <;> simp only [otherPar, Bool.toNat_true, Bool.toNat_false] at v <;> omega

variable (w : Path) (j : ℕ)

/-- The coordinate of the outer child of slot `j+1+g`, at age `g+2`. -/
def oc (g : ℕ) : ℤ := 4 * zc w j g + 3 * ((!(ob w j g)).toNat : ℤ)

theorem outer_at (g : ℕ) : (frame w j).atSite (g+2) (outer w (j+1+g)) (oc w j g) := by
  have t := tgt_at w j g
  have nb : (!(w.dir (j+1+g))) = (frame w j).turnBit (!(ob w j g)) := by
    rw [turnBit_not, turn_ob]
  have s1 := (frame w j).stepSite t (!(ob w j g))
  rw [← nb] at s1
  have s2 := (frame w j).stepSite s1 (!(ob w j g))
  rw [← nb] at s2
  have e : outer w (j+1+g) = step (Sibling w (j+1+g)) (!(w.dir (j+1+g))) := rfl
  rw [e]
  refine at_congr s2 ?_
  unfold oc Geometry.same
  ring_nf

/-- The subtree of the outer child of slot `j+1+g` at age `g+2+h`. -/
theorem desc_at (g h : ℕ) (y : Site) (d : Desc (outer w (j+1+g)) h y) :
    ∃ m : ℤ, 0 ≤ m ∧ m < 2^h ∧ (frame w j).atSite (g+2+h) y (oc w j g * 2^h + m) := by
  induction h generalizing y with
  | zero =>
    have e : y = outer w (j+1+g) := d
    subst e
    exact ⟨0, le_rfl, by norm_num, by simpa using outer_at w j g⟩
  | succ h ih =>
    obtain ⟨x, b, dx, rfl⟩ := d
    obtain ⟨m, m0, m1, hx⟩ := ih x dx
    have s := (frame w j).stepSite hx ((frame w j).turnBit b)
    rw [turnBit_turnBit] at s
    have c1 : (((frame w j).turnBit b).toNat : ℤ) ≤ 1 := by
      exact_mod_cast Bool.toNat_le _
    have c0 : (0 : ℤ) ≤ ((frame w j).turnBit b).toNat := by positivity
    refine ⟨2*m + ((frame w j).turnBit b).toNat, by linarith, ?_, ?_⟩
    · rw [pow_succ]; omega
    · rw [show g+2+(h+1) = (g+2+h)+1 by ring]
      refine at_congr s ?_
      unfold Geometry.same
      ring_nf

/-- The X positions of slot `j+1+g` at age `g+2+h`: `1024 + oc g · 2^h + [0, 2^h]`. -/
theorem X_at (g h : ℕ) (x : Site) (hx : Entry (outer w (j+1+g)) h x) :
    ∃ m : ℤ, 0 ≤ m ∧ m ≤ 2^h ∧ (frame w j).atSite (g+2+h) x (1024 + (oc w j g * 2^h + m)) := by
  obtain ⟨nd, b, y, ⟨P, c, dP, rfl⟩, e⟩ := hx
  obtain ⟨m, m0, m1, hP⟩ := desc_at w j g h P dP
  have ne : x ≠ P := by rintro rfl; exact nd dP
  have e' : step x b = step P ((frame w j).turnBit ((frame w j).turnBit c)) := by
    rw [turnBit_turnBit]; exact e
  have o := (frame w j).otherSite hP ((frame w j).turnBit c) b ne e'
  have c1 : (((frame w j).turnBit c).toNat : ℤ) ≤ 1 := by exact_mod_cast Bool.toNat_le _
  have c0 : (0 : ℤ) ≤ ((frame w j).turnBit c).toNat := by positivity
  refine ⟨m + ((frame w j).turnBit c).toNat, by linarith, by linarith, ?_⟩
  refine at_congr o ?_
  unfold Geometry.same
  ring_nf

/-- The near boundary lies in the X interval of slot `j+1+g` iff the first oriented `1` is at
`g`. -/
theorem bnd_iff (g h : ℕ) :
    (∃ m : ℤ, 0 ≤ m ∧ m ≤ 2^h ∧ oc w j g * 2^h + m = 2^(g+2+h)) ↔
      (∀ l < g, ob w j l = false) ∧ ob w j g = true := by
  have b := zc_bounds w j g
  have P0 : (0 : ℤ) < 2^h := by positivity
  have e4 : (2 : ℤ)^(g+2+h) = 4 * 2^g * 2^h := by rw [pow_add, pow_add]; ring
  constructor
  · rintro ⟨m, m0, m1, e⟩
    rw [e4] at e
    unfold oc at e
    set r := zc w j g - 2^g with hr
    have r0 : 0 ≤ r := by linarith
    have n0 : (0 : ℤ) ≤ ((!(ob w j g)).toNat : ℤ) := by positivity
    have k : 4 * r * 2^h + 3 * ((!(ob w j g)).toNat : ℤ) * 2^h + m = 0 := by
      rw [hr]; linear_combination e
    have a1 : 0 ≤ 4 * r * 2^h := mul_nonneg (mul_nonneg (by norm_num) r0) P0.le
    have a2 : 0 ≤ 3 * ((!(ob w j g)).toNat : ℤ) * 2^h := mul_nonneg (mul_nonneg (by norm_num) n0) P0.le
    have z1 : 4 * r * 2^h = 0 := by linarith
    have z2 : 3 * ((!(ob w j g)).toNat : ℤ) * 2^h = 0 := by linarith
    have rz : r = 0 := by
      rcases mul_eq_zero.mp z1 with h1 | h1
      · linarith
      · exact absurd h1 P0.ne'
    have nz : ((!(ob w j g)).toNat : ℤ) = 0 := by
      rcases mul_eq_zero.mp z2 with h1 | h1
      · linarith
      · exact absurd h1 P0.ne'
    have zg : zc w j g = 2^g := by linarith
    refine ⟨(zc_low w j g).mp zg, ?_⟩
    cases h : ob w j g
    · rw [h] at nz; simp at nz
    · rfl
  · rintro ⟨low, one⟩
    have zg := (zc_low w j g).mpr low
    refine ⟨0, le_rfl, P0.le, ?_⟩
    unfold oc
    rw [zg, one, e4]
    simp

/-- First Lemma 1a, `f ≤ z − 1`: through age eight the near site is an X position of slot
`j+1+g` iff the first oriented `1` is at `g` (place `f = g+1`). -/
theorem near_X (g h : ℕ) (hi : g + 2 + h ≤ 8) (y : Site)
    (hy : (frame w j).atSite (g+2+h) y (1024 + 2^(g+2+h))) :
    Entry (outer w (j+1+g)) h y ↔ (∀ l < g, ob w j l = false) ∧ ob w j g = true := by
  have b := zc_bounds w j g
  have P0 : (1 : ℤ) ≤ 2^h := one_le_pow₀ (by norm_num)
  have Q0 : (1 : ℤ) ≤ 2^g := one_le_pow₀ (by norm_num)
  have e4 : (2 : ℤ)^(g+2+h) = 4 * 2^g * 2^h := by rw [pow_add, pow_add]; ring
  have i8 : (2 : ℤ)^(g+2+h) ≤ 256 := by
    calc (2 : ℤ)^(g+2+h) ≤ 2^8 := pow_le_pow_right₀ (by norm_num) hi
      _ = 256 := by norm_num
  have n0 : (0 : ℤ) ≤ ((!(ob w j g)).toNat : ℤ) := by positivity
  have n1 : ((!(ob w j g)).toNat : ℤ) ≤ 1 := by exact_mod_cast Bool.toNat_le _
  have PP : (0 : ℤ) ≤ 2^h := by positivity
  have QP : (0 : ℤ) ≤ 2^g * 2^h := by positivity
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
  constructor
  · intro hx
    obtain ⟨m, m0, m1, hm⟩ := X_at w j g h y hx
    refine (bnd_iff w j g h).mp ⟨m, m0, m1, ?_⟩
    have s := same_eq (by linarith) (by linarith) (by linarith) (by linarith)
      (coord_same w j hm hy)
    linarith
  · intro pat
    obtain ⟨m, m0, m1, hm⟩ := (bnd_iff w j g h).mpr pat
    -- the leftmost descendant and its other parent
    let d := (frame w j).turnBit false
    let lm : ℕ → Site := fun n => Nat.rec (outer w (j+1+g)) (fun _ x => step x d) n
    have lm_desc : ∀ n, Desc (outer w (j+1+g)) n (lm n) := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => exact ⟨lm n, d, ih, rfl⟩
    have lm_at : ∀ n, (frame w j).atSite (g+2+n) (lm n) (oc w j g * 2^n) := by
      intro n
      induction n with
      | zero =>
        show (frame w j).atSite (g+2+0) (outer w (j+1+g)) (oc w j g * 2^0)
        simpa using outer_at w j g
      | succ n ih =>
        have s := (frame w j).stepSite ih false
        rw [show g+2+(n+1) = (g+2+n)+1 by ring]
        refine at_congr s ?_
        unfold Geometry.same
        simp only [Bool.toNat_false, Nat.cast_zero, add_zero]
        ring_nf
    let x := otherPar (lm h) d
    have xs : step x (!d) = step (lm h) d := step_otherPar _ _
    have xa := (frame w j).otherSite (lm_at h) false (!d) (otherPar_ne _ _) xs
    simp only [Bool.toNat_false, Nat.cast_zero, add_zero] at xa
    have m00 : m = 0 := by
      unfold oc at hm
      have zg := (zc_low w j g).mpr pat.1
      rw [zg, pat.2, e4] at hm
      simp only [Bool.not_true, Bool.toNat_false, Nat.cast_zero, mul_zero, add_zero] at hm
      linarith
    rw [m00, add_zero] at hm
    have xy : x = y := by
      rw [hm] at xa
      exact (frame w j).siteUnique xa hy
    rw [← xy]
    refine ⟨?_, !d, lm (h+1), lm_desc (h+1), xs⟩
    intro dx
    obtain ⟨m', m0', m1', hx'⟩ := desc_at w j g h x dx
    have s : Int.ModEq 2049 (oc w j g * 2^h + m') (1024 + oc w j g * 2^h) :=
      coord_same w j hx' xa
    have dv : (2049 : ℤ) ∣ 1024 - m' := by
      have := Int.ModEq.dvd s
      rwa [show 1024 + oc w j g * 2^h - (oc w j g * 2^h + m') = 1024 - m' by ring] at this
    obtain ⟨k, hk⟩ := dv
    have h64 : (2 : ℤ)^h ≤ 64 := by
      have u : (2:ℤ)^h ≤ 2^g * 2^h := le_mul_of_one_le_left PP Q0
      linarith
    omega

/-- At most one later slot's X interval holds the near site. -/
theorem near_X_unique (g₁ h₁ g₂ h₂ : ℕ) (e : g₁ + 2 + h₁ = g₂ + 2 + h₂) (hi : g₁ + 2 + h₁ ≤ 8)
    (y : Site) (hy : (frame w j).atSite (g₁+2+h₁) y (1024 + 2^(g₁+2+h₁)))
    (x₁ : Entry (outer w (j+1+g₁)) h₁ y) (x₂ : Entry (outer w (j+1+g₂)) h₂ y) : g₁ = g₂ := by
  have p₁ := (near_X w j g₁ h₁ hi y hy).mp x₁
  rw [e] at hi hy
  have p₂ := (near_X w j g₂ h₂ hi y hy).mp x₂
  rcases lt_trichotomy g₁ g₂ with l | l | l
  · have := p₂.1 g₁ l; rw [p₁.2] at this; simp at this
  · exact l
  · have := p₁.1 g₂ l; rw [p₂.2] at this; simp at this

/-- The near site is not both an X position and `A` at the same age. -/
theorem near_X_not_A (g h : ℕ) (hi : g + 2 + h ≤ 8) (y : Site)
    (hy : (frame w j).atSite (g+2+h) y (1024 + 2^(g+2+h)))
    (x : Entry (outer w (j+1+g)) h y) : y ≠ siteA w (j+1+(g+2+h)) := by
  intro a
  have p := (near_X w j g h hi y hy).mp x
  have q := (near_A w j (g+2+h) hi y hy).mp a g (by omega)
  rw [p.2] at q
  simp at q

/-- The near site is not both an X position and `D` at the same age. -/
theorem near_X_not_D (g h : ℕ) (hi : g + 2 + h ≤ 8) (y : Site)
    (hy : (frame w j).atSite (g+2+h) y (1024 + 2^(g+2+h)))
    (x : Entry (outer w (j+1+g)) h y) : y ≠ siteD w (j+1+(g+2+h)) := by
  intro d
  have p := (near_X w j g h hi y hy).mp x
  have q := ((near_D w j (g+2+h) hi y hy).mp d).1 g (by omega)
  rw [p.2] at q
  simp at q

#print axioms desc_at
#print axioms X_at
#print axioms bnd_iff
#print axioms near_X
#print axioms near_X_unique
#print axioms near_X_not_A
#print axioms near_X_not_D
end
end Short2755.Primary.RootGame.Alias29.Contacts.Near
