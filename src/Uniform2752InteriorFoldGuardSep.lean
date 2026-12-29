import Uniform2752InteriorFoldNearX
import Alias29ContactsGuard

/-!
# Guard separation at dates 44 and 45

Sites §3, *Simultaneous contacts*, last paragraph (`docs/reduction/Uniform2754WorkerThreeEarlySites.md`;
`check_sites` in `docs/reduction/scripts/Uniform2754WorkerThreeEarlyWords.py`), for InteriorFold plan
§3, *Guard*.  Guard witnesses at 44 sit at offsets `J ∪ {0}`, `J = {±512, ±513, ±1024}`, from the
target (`Support`, `guardSupport`).  The X positions are those of `Uniform2752InteriorFoldNearX`
(`Entry` into the outer child's subtree), read in the first frame at `j = 34`, so ages 9 and 10 are
dates 44 and 45.

* `sep44`: an X position at date 44 of slot `35 + g`, `g ≤ 7`, has an offset in `J ∪ {0}` only when
  `g = 0` (slot 35, depth 7) and it is an endpoint of that slot's interval (`m = 0` or `m = 128`).
  These are the two age-seven endpoints of slot 35 omitted in Sites §2.
* `sep45`: a parent at date 44 of an X position at date 45 of slot `35 + g`, `1 ≤ g ≤ 8`, has offset
  outside `{-3, …, 3} ∪ {±512, ±513, ±1023, ±1024}` (`Forbidden`), except at slot 43 (`g = 8`) at the
  near boundary `m = c_8` of its two-point interval.  Only the far boundary is used there.  So
  prescribing a bit to reach 45 never uses a guard column, the `O` offset `±1023`, the target or an
  exit at distance at most three.

The offsets are `x - w_44` as integers mod 2049 (`diff_same`).
-/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Near
open Finset Cover
noncomputable section
set_option autoImplicit false

/-- Two sites in one frame: their difference is the difference of coordinates, up to sign. -/
theorem diff_same (f : FrameOf) {i : ℕ} {x y : Site} {X Z : ℤ} (hx : f.atSite i x X)
    (hy : f.atSite i y Z) :
    Int.ModEq 2049 (((x.val : ℕ) : ℤ) - ((y.val : ℕ) : ℤ)) (X - Z) ∨
      Int.ModEq 2049 (((x.val : ℕ) : ℤ) - ((y.val : ℕ) : ℤ)) (-(X - Z)) := by
  have s := Int.ModEq.sub (hx : Int.ModEq 2049 _ X) (hy : Int.ModEq 2049 _ Z)
  unfold Geometry.orient at s
  cases h : f.reverse <;> simp only [h, if_true, if_false, Bool.false_eq_true] at s
  · left
    have e : ((x.val : ℕ) : ℤ) - ((y.val : ℕ) : ℤ) =
        (((x.val : ℕ) : ℤ) - Geometry.size i * ((f.site.val : ℕ) : ℤ)) -
          (((y.val : ℕ) : ℤ) - Geometry.size i * ((f.site.val : ℕ) : ℤ)) := by ring
    rw [e]; exact s
  · right
    have e : ((x.val : ℕ) : ℤ) - ((y.val : ℕ) : ℤ) =
        -((Geometry.size i * ((f.site.val : ℕ) : ℤ) - ((x.val : ℕ) : ℤ) + (Geometry.size i - 1)) -
          (Geometry.size i * ((f.site.val : ℕ) : ℤ) - ((y.val : ℕ) : ℤ) + (Geometry.size i - 1))) := by
      ring
    rw [e]; exact s.neg

/-- The target coordinate splits at any earlier age. -/
theorem zc_add (w : Path) (j a : ℕ) : ∀ n, ∃ R : ℤ, 0 ≤ R ∧ R < 2^n ∧
    zc w j (a + n) = zc w j a * 2^n + R
  | 0 => ⟨0, le_rfl, by norm_num, by simp⟩
  | n+1 => by
    obtain ⟨R, r0, r1, e⟩ := zc_add w j a n
    have c1 : ((ob w j (a+n)).toNat : ℤ) ≤ 1 := by exact_mod_cast Bool.toNat_le _
    have c0 : (0 : ℤ) ≤ (ob w j (a+n)).toNat := by positivity
    refine ⟨2*R + (ob w j (a+n)).toNat, by linarith, ?_, ?_⟩
    · rw [pow_succ]; omega
    · rw [show a + (n+1) = (a+n)+1 by ring]
      show 2 * zc w j (a+n) + _ = _
      rw [e, pow_succ]; ring

theorem not_toNat (c : Bool) : ((!c).toNat : ℤ) = 1 - (c.toNat : ℤ) := by cases c <;> rfl

/-- Offsets of the near band at the last two dates. -/
def Forbidden (z : ℤ) : Prop := ∃ a : ℤ,
    ((-3 ≤ a ∧ a ≤ 3) ∨ a = 512 ∨ a = -512 ∨ a = 513 ∨ a = -513 ∨ a = 1023 ∨ a = -1023 ∨
      a = 1024 ∨ a = -1024) ∧ Int.ModEq 2049 a z

theorem support_neg {z : ℤ} (s : Support (-z)) : Support z := by
  obtain ⟨a, ha, e⟩ := s
  have e' : Int.ModEq 2049 a (-z) := e
  refine ⟨-a, ?_, ?_⟩
  · rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  · have := e'.neg
    rwa [neg_neg] at this

theorem forbidden_neg {z : ℤ} (s : Forbidden (-z)) : Forbidden z := by
  obtain ⟨a, ha, e⟩ := s
  have e' : Int.ModEq 2049 a (-z) := e
  refine ⟨-a, ?_, ?_⟩
  · rcases ha with ⟨l, u⟩|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · left; constructor <;> linarith
    all_goals norm_num
  · have := e'.neg
    rwa [neg_neg] at this

theorem modeq_k {a z : ℤ} (e : Int.ModEq 2049 a z) : ∃ k : ℤ, a - z = 2049 * k := by
  obtain ⟨k, hk⟩ := (Int.ModEq.dvd e.symm)
  exact ⟨k, by linarith⟩

theorem toNat01 (c : Bool) : ((c.toNat : ℤ) = 0 ∧ c = false) ∨ ((c.toNat : ℤ) = 1 ∧ c = true) := by
  cases c <;> simp

/-- A supported offset, read through either frame orientation. -/
theorem support_of {x y : Site} {X Z : ℤ} (d : Int.ModEq 2049 (((x.val : ℕ) : ℤ) - ((y.val : ℕ) : ℤ)) (X - Z) ∨
      Int.ModEq 2049 (((x.val : ℕ) : ℤ) - ((y.val : ℕ) : ℤ)) (-(X - Z)))
    (hs : Support (((x.val : ℕ) : ℤ) - ((y.val : ℕ) : ℤ))) :
    ∃ a k : ℤ, (a = 0 ∨ a = 512 ∨ a = -512 ∨ a = 513 ∨ a = -513 ∨ a = 1024 ∨ a = -1024) ∧
      a - (X - Z) = 2049 * k := by
  obtain ⟨a, ha, e⟩ := hs
  have e' : Int.ModEq 2049 a _ := e
  rcases d with d | d
  · obtain ⟨k, hk⟩ := modeq_k (e'.trans d)
    exact ⟨a, k, ha, hk⟩
  · obtain ⟨b, hb, f⟩ := support_neg (z := X - Z) ⟨a, ha, e'.trans d⟩
    obtain ⟨k, hk⟩ := modeq_k f
    exact ⟨b, k, hb, hk⟩

theorem forbidden_of {x y : Site} {X Z : ℤ} (d : Int.ModEq 2049 (((x.val : ℕ) : ℤ) - ((y.val : ℕ) : ℤ)) (X - Z) ∨
      Int.ModEq 2049 (((x.val : ℕ) : ℤ) - ((y.val : ℕ) : ℤ)) (-(X - Z)))
    (hs : Forbidden (((x.val : ℕ) : ℤ) - ((y.val : ℕ) : ℤ))) : Forbidden (X - Z) := by
  obtain ⟨a, ha, e⟩ := hs
  rcases d with d | d
  · exact ⟨a, ha, e.trans d⟩
  · exact forbidden_neg ⟨a, ha, e.trans d⟩

theorem pow_small (n : ℕ) (hn : n ≤ 7) : (1 : ℤ) ≤ 2^n ∧ (2 : ℤ)^n ≤ 128 ∧ (n < 7 → (2:ℤ)^n ≤ 64) ∧
    (0 < n → (2 : ℤ) ≤ 2^n) := by
  interval_cases n <;> norm_num

variable (w : Path)

/-- **Separation at 44.**  An X position of slot `35 + g` at date 44 has a guard offset only at
an endpoint of slot 35's interval. -/
theorem sep44 (g : ℕ) (hg : g ≤ 7) (x : Site) (hx : Entry (outer w (34+1+g)) (7-g) x)
    (hs : Support (((x.val : ℕ) : ℤ) - (((w.site 44).val : ℕ) : ℤ))) :
    g = 0 ∧ ∃ m : ℤ, (m = 0 ∨ m = 128) ∧
      (frame w 34).atSite 9 x (1024 + (oc w 34 0 * 2^7 + m)) := by
  obtain ⟨m, m0, m1, hm⟩ := X_at w 34 g (7-g) x hx
  rw [show g + 2 + (7 - g) = 9 by omega] at hm
  have ht : (frame w 34).atSite 9 (w.site 44) (zc w 34 9) := tgt_at w 34 9
  obtain ⟨a, k, ha, hk⟩ := support_of (diff_same (frame w 34) hm ht) hs
  obtain ⟨R, r0, r1, eR⟩ := zc_add w 34 (g+1) (7-g+1)
  rw [show g + 1 + (7 - g + 1) = 9 by omega, pow_succ] at eR
  rw [pow_succ] at r1
  have zg1 : zc w 34 (g+1) = 2 * zc w 34 g + ((ob w 34 g).toNat : ℤ) := rfl
  have oce : oc w 34 g = 4 * zc w 34 g + 3 * ((!(ob w 34 g)).toNat : ℤ) := rfl
  rw [eR, zg1, oce, not_toNat] at hk
  generalize hL : (2:ℤ)^(7-g) = L at hk r1 hm
  have Lb : (g = 0 ∧ L = 128) ∨ (1 ≤ L ∧ L ≤ 64) := by
    rcases Nat.eq_zero_or_pos g with h | h
    · left; subst h; rw [← hL]; norm_num
    · right; rw [← hL]
      obtain ⟨p1, -, p3, -⟩ := pow_small (7-g) (by omega)
      exact ⟨p1, p3 (by omega)⟩
  have key : g = 0 ∧ L = 128 ∧ (m = 0 ∨ m = 128) := by
    rcases toNat01 (ob w 34 g) with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [c] at hk
    · have h0 : a - 1024 - 3*L - m + R = 2049*k := by linear_combination hk
      rcases Lb with ⟨g0, L0⟩ | ⟨l1, l2⟩ <;>
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
    · have h1 : a - 1024 + 2*L - m + R = 2049*k := by linear_combination hk
      rcases Lb with ⟨g0, L0⟩ | ⟨l1, l2⟩ <;>
        rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  obtain ⟨g0, L0, me⟩ := key
  subst g0; subst L0
  refine ⟨rfl, m, me, ?_⟩
  simpa using hm

/-- **Separation at 45.**  A parent at 44 of an X position of slot `35 + g` at date 45 has a
forbidden offset only at slot 43's near boundary. -/
theorem sep45 (g : ℕ) (hg1 : 1 ≤ g) (hg : g ≤ 8) (x : Site) (hx : Entry (outer w (34+1+g)) (8-g) x)
    (P : Site) (b : Bool) (hP : step P b = x)
    (bad : Forbidden (((P.val : ℕ) : ℤ) - (((w.site 44).val : ℕ) : ℤ))) :
    g = 8 ∧ (frame w 34).atSite 10 x (1024 + (oc w 34 8 + ((ob w 34 8).toNat : ℤ))) := by
  obtain ⟨m, m0, m1, hm⟩ := X_at w 34 g (8-g) x hx
  rw [show g + 2 + (8 - g) = 10 by omega] at hm
  let f := frame w 34
  let pc : ℤ := Geometry.orient f.reverse ((f.site.val : ℕ) : ℤ) ((P.val : ℕ) : ℤ) 9
  have hp : f.atSite 9 P pc := rfl
  have s := f.stepSite hp (f.turnBit b)
  rw [turnBit_turnBit, hP] at s
  have b1 : ((f.turnBit b).toNat : ℤ) ≤ 1 := by exact_mod_cast Bool.toNat_le _
  have b0 : (0:ℤ) ≤ ((f.turnBit b).toNat : ℤ) := by positivity
  have sx := coord_same w 34 s hm
  obtain ⟨ks, hks⟩ := modeq_k sx
  have ht : f.atSite 9 (w.site 44) (zc w 34 9) := tgt_at w 34 9
  obtain ⟨a, ha, e⟩ := forbidden_of (diff_same f hp ht) bad
  obtain ⟨k, hk⟩ := modeq_k e
  obtain ⟨R, r0, r1, eR⟩ := zc_add w 34 (g+1) (8-g)
  rw [show g + 1 + (8 - g) = 9 by omega] at eR
  have zg1 : zc w 34 (g+1) = 2 * zc w 34 g + ((ob w 34 g).toNat : ℤ) := rfl
  have oce : oc w 34 g = 4 * zc w 34 g + 3 * ((!(ob w 34 g)).toNat : ℤ) := rfl
  rw [eR, zg1] at hk
  rw [oce, not_toNat] at hks
  generalize hL : (2:ℤ)^(8-g) = L at hk hks r1 hm
  have Lb : (g = 8 ∧ L = 1) ∨ (2 ≤ L ∧ L ≤ 128) := by
    rcases Nat.lt_or_ge g 8 with h | h
    · right; rw [← hL]
      obtain ⟨-, p2, -, p4⟩ := pow_small (8-g) (by omega)
      exact ⟨p4 (by omega), p2⟩
    · left; have g8 : g = 8 := by omega
      subst g8; rw [← hL]; norm_num
  generalize ((f.turnBit b).toNat : ℤ) = t at hks b0 b1
  have key : g = 8 ∧ L = 1 ∧ m = ((ob w 34 g).toNat : ℤ) := by
    rcases toNat01 (ob w 34 g) with ⟨c, -⟩ | ⟨c, -⟩ <;> rw [c] at hk hks ⊢
    · have H : 2*a - 1024 - 3*L - m + t + 2*R = 2049*(2*k + ks) := by
        linear_combination 2*hk + hks
      clear hk hks hm eR
      generalize 2*k + ks = Q at H
      have aB : -1024 ≤ a ∧ a ≤ 1024 := by
        rcases ha with ⟨l, u⟩|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      have qB : Q = -1 ∨ Q = 0 := by
        have : -2*2049 < 2049*Q ∧ 2049*Q < 2049 := by
          rcases Lb with ⟨-, L0⟩ | ⟨l1, l2⟩ <;> constructor <;> linarith
        omega
      rcases Lb with ⟨g0, L0⟩ | ⟨l1, l2⟩ <;> rcases qB with rfl | rfl
      all_goals first
        | (exfalso; rcases ha with ⟨l, u⟩|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
        | (rcases ha with ⟨l, u⟩|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
    · have H : 2*a - 1024 + 2*L - m + t + 2*R = 2049*(2*k + ks) := by
        linear_combination 2*hk + hks
      clear hk hks hm eR
      generalize 2*k + ks = Q at H
      have aB : -1024 ≤ a ∧ a ≤ 1024 := by
        rcases ha with ⟨l, u⟩|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
      have qB : Q = -1 ∨ Q = 0 := by
        have : -2*2049 < 2049*Q ∧ 2049*Q < 2049 := by
          rcases Lb with ⟨-, L0⟩ | ⟨l1, l2⟩ <;> constructor <;> linarith
        omega
      rcases Lb with ⟨g0, L0⟩ | ⟨l1, l2⟩ <;> rcases qB with rfl | rfl
      all_goals first
        | (exfalso; rcases ha with ⟨l, u⟩|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
        | (rcases ha with ⟨l, u⟩|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega)
  obtain ⟨g8, L1, mc⟩ := key
  subst g8; subst L1
  rw [mc] at hm
  simpa using hm

#print axioms diff_same
#print axioms sep44
#print axioms sep45
end
end Short2755.Primary.RootGame.Alias29.Contacts.Near
