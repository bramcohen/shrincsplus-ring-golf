import Uniform2754HighSourceOrderedEventOrdRootGeom
import Uniform2754HighSourceOrderedEventOrdForestCoord
import Uniform2754HighSourceOrderedEventOrdForestLocal
/-!
The geometry inputs `hR`, `hf` of `ForestMass.Upper.sliceStep` for the chain's roots `fullRoots` (rabatelr-1).

* `fullRoots_sub` : `(kids (fullRoots n)).image cc ⊆ Date.pair (2 * cc (rt (n - 1)) - 2)`, every `n`.
* `fullRoots_aligned` : `Date.Aligned (2 * cc (rt (n - 1)) - 2) (cc (rt n))`, every `n ≥ 1`.
* `forest_rootKid`, `forest_win`, `forest_aligned` : the same shape from amine's `Forest.eps`, `par0`, `par1`, `d1`,
  in the date-`t` line `cc = -2 c` (offsets from the path), with the closed forms `relPar`, `relWin`.
* `Upper.sliceStep_root` : `Upper.sliceStep` for `roots = fullRoots`, with `p = cc (rt (n - 1))`, `t = cc (rt n)`,
  so only the plan remains.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace EventObl
namespace ForestMass
open Finset
noncomputable section
local notation "C" => ZMod 2049

/-! ### The chain's root kids `kids (fullRoots n)` in absolute `cc` -/

theorem kids_fullRoots (path : ℕ → Site) (bit : ℕ → Bool) {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ 45) :
    kids (fullRoots path bit n) = rootKids path bit (n - 1) := by
  ext z
  rw [mem_kids, fullRoots, if_pos ⟨h1, h2⟩, rootKids, mem_insert, mem_singleton]
  constructor
  · rintro ⟨x, hx, b, rfl⟩
    rw [mem_singleton] at hx
    subst hx
    cases b
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨_, mem_singleton_self _, false, rfl⟩
    · exact ⟨_, mem_singleton_self _, true, rfl⟩

theorem kids_fullRoots_out (path : ℕ → Site) (bit : ℕ → Bool) {n : ℕ} (h : ¬ (1 ≤ n ∧ n ≤ 45)) :
    kids (fullRoots path bit n) = ∅ := by
  ext z
  simp [mem_kids, fullRoots, if_neg h]

/-- `hR` of `Upper.sliceStep` for the chain's roots, at every date `n`, with `p = cc (rt (n - 1))`. -/
theorem fullRoots_sub (path : ℕ → Site) (bit : ℕ → Bool) (n : ℕ) :
    (kids (fullRoots path bit n)).image cc ⊆ Date.pair (2 * cc (rt path bit (n - 1)) - 2) := by
  by_cases h : 1 ≤ n ∧ n ≤ 45
  · rw [kids_fullRoots path bit h.1 h.2]
    exact rootKids_sub path bit (n - 1)
  · rw [kids_fullRoots_out path bit h, image_empty]
    exact empty_subset _

/-- `hf` of `Upper.sliceStep` for the chain's roots, at every date `n ≥ 1`, with `t = cc (rt n)`. -/
theorem fullRoots_aligned (path : ℕ → Site) (bit : ℕ → Bool)
    (hp : ∀ s, path (s + 1) = step (path s) (bit s)) {n : ℕ} (h1 : 1 ≤ n) :
    Date.Aligned (2 * cc (rt path bit (n - 1)) - 2) (cc (rt path bit n)) := by
  have h := aligned_rt path bit hp (n - 1)
  rwa [Nat.sub_add_cancel h1] at h

/-! ### The same shape from amine's `Forest.eps`, `par0`, `par1`, `d1` (offsets from the path)

At the reference date `t` the line coordinate is `cc = -2 c` (amine's CSV). -/

theorem eps_eq (bit : ℕ → Bool) (t : ℕ) :
    Forest.eps bit t = 1 - 2 * (((bit (t - 1)).toNat : ℕ) : Forest.Off) := by
  unfold Forest.eps
  cases bit (t - 1) <;> decide

theorem two_inv : (2 : Forest.Off) * 1025 = 1 := by decide

theorem half_eq_iff (c k e : Forest.Off) : (c + k) * 1025 = e ↔ c = 2 * e - k := by
  constructor
  · intro h
    linear_combination 2 * h - (c + k) * two_inv
  · rintro rfl
    linear_combination e * two_inv

/-- The kids of the root `eps (t - 1)` at date `t`: offsets `2 eps (t - 1) - bit (t - 1)` and that plus one. -/
theorem d1_ne_zero_iff (bit : ℕ → Bool) (t : ℕ) (c : Forest.Off) :
    Forest.d1 bit t c ≠ 0 ↔ c = 2 * Forest.eps bit (t - 1) - (((bit (t - 1)).toNat : ℕ) : Forest.Off) ∨
      c = 2 * Forest.eps bit (t - 1) - (((bit (t - 1)).toNat : ℕ) : Forest.Off) + 1 := by
  have A : Forest.par0 bit t c = Forest.eps bit (t - 1) ↔
      c = 2 * Forest.eps bit (t - 1) - (((bit (t - 1)).toNat : ℕ) : Forest.Off) :=
    half_eq_iff _ _ _
  have B : Forest.par1 bit t c = Forest.eps bit (t - 1) ↔
      c = 2 * Forest.eps bit (t - 1) - (((bit (t - 1)).toNat : ℕ) : Forest.Off) + 1 := by
    have e1 := half_eq_iff c ((((bit (t - 1)).toNat : ℕ) : Forest.Off) - 1) (Forest.eps bit (t - 1))
    have e1' : Forest.par1 bit t c = (c + ((((bit (t - 1)).toNat : ℕ) : Forest.Off) - 1)) * 1025 := by
      unfold Forest.par1; ring
    rw [e1', e1]
    constructor <;> intro h <;> linear_combination h
  rw [← A, ← B]
  unfold Forest.d1
  split_ifs with h0 h1 h1 <;> simp [h0, h1]

/-- amine's root kids at date `t ≥ 2`, read in the date-`t` line `cc = -2 c`, are the pair at
`2 relPar - 2` (`relPar bit (t - 2) = 4 bit (t - 2) - 2 + bit (t - 1)`), the closed form of `hR`. -/
theorem forest_rootKid (bit : ℕ → Bool) {t : ℕ} (ht : 2 ≤ t) (c : Forest.Off) :
    Forest.d1 bit t c ≠ 0 ↔ -2 * c ∈ Date.pair (2 * ((relPar bit (t - 2) : ℤ) : C) - 2) := by
  have hs : t - 2 + 1 = t - 1 := by omega
  have hs' : t - 1 - 1 = t - 2 := by omega
  rw [d1_ne_zero_iff, eps_eq, hs', Date.pair, mem_insert, mem_singleton, relPar, hs]
  have key (x y : Forest.Off) : -2 * x = -2 * y ↔ x = y := by
    constructor
    · intro h
      linear_combination (-1025) * h - (x - y) * two_inv
    · rintro rfl; rfl
  push_cast
  constructor
  · rintro (h | h)
    · right; rw [h]; ring
    · left; rw [h]; ring
  · rintro (h | h)
    · right
      have : -2 * c = -2 * (2 * (1 - 2 * (((bit (t - 2)).toNat : ℕ) : Forest.Off)) -
          (((bit (t - 1)).toNat : ℕ) : Forest.Off) + 1) := by rw [h]; ring
      exact (key _ _).mp this
    · left
      have : -2 * c = -2 * (2 * (1 - 2 * (((bit (t - 2)).toNat : ℕ) : Forest.Off)) -
          (((bit (t - 1)).toNat : ℕ) : Forest.Off)) := by rw [h]; ring
      exact (key _ _).mp this

/-- amine's child root `eps t`, read in the date-`t` line, is `relWin bit (t - 2) = 4 bit (t - 1) - 2`. -/
theorem forest_win (bit : ℕ → Bool) {t : ℕ} (ht : 2 ≤ t) :
    -2 * Forest.eps bit t = ((relWin bit (t - 2) : ℤ) : C) := by
  have hs : t - 2 + 1 = t - 1 := by omega
  rw [eps_eq, relWin, hs]
  push_cast
  ring

/-- `hf` in the date-`t` line, for every bit pattern: `Aligned (2 relPar - 2) relWin`. -/
theorem forest_aligned (bit : ℕ → Bool) (a : ℕ) :
    Date.Aligned (2 * ((relPar bit a : ℤ) : C) - 2) ((relWin bit a : ℤ) : C) := by
  unfold relPar relWin
  cases bit a <;> cases bit (a + 1) <;> simp
  · exact aligned_of 1027 (by norm_num) (by norm_num) (by ring)
  · exact aligned_of 1029 (by norm_num) (by norm_num) (by ring)
  · exact aligned_of 1019 (by norm_num) (by norm_num) (by ring)
  · exact aligned_of 1021 (by norm_num) (by norm_num) (by ring)

/-- w2's per-date K = 0 step for the chain's roots: `hR` and `hf` are discharged, the plan remains. -/
theorem Upper.sliceStep_root (path : ℕ → Site) (bit : ℕ → Bool)
    (hp : ∀ s, path (s + 1) = _root_.Short2755.Primary.RootGame.Alias29.step (path s) (bit s))
    {q : ℚ} {r F a b : ℕ → ℚ} {u M : Field} {N n : ℕ} {k v : ℚ} {env : C → ℚ} {B kapt : ℝ}
    (H : Upper (fullRoots path bit)
      (bearing q r F (fullRoots path bit) b (table q r F (fullRoots path bit) a b N)) u M n)
    (hr : RatesOK q r F) (ha : ∀ s, 0 ≤ a s) (hb : ∀ s, 0 ≤ b s)
    (hB : 0 ≤ B) (hk : 0 ≤ kapt) (hv : kapt ≤ (v : ℝ))
    (bound : ∀ z, u n z * incoming (M n) z * B * kapt ≤ (env (cc z) : ℝ))
    (h0 : 0 ≤ k) (h1 : 1 ≤ n)
    (plan : Date.Local.Plan k v env (2 * cc (rt path bit (n - 1)) - 2) (cc (rt path bit n))) :
    SliceStep 6 (k:ℝ) kapt 6 (↑(8628 / 100000 : ℚ)) B
      (window (cc (rt path bit (n - 1)) + 1023) 4) (window (cc (rt path bit n) + 1023) 4)
      (background q r F (fullRoots path bit) a b N (n+1)) (kids (fullRoots path bit n)) curRS nxtRS :=
  H.sliceStep hr ha hb hB hk hv bound h0 _ _ (fullRoots_sub path bit n)
    (fullRoots_aligned path bit hp h1) plan

#print axioms fullRoots_sub
#print axioms fullRoots_aligned
#print axioms forest_rootKid
#print axioms forest_win
#print axioms forest_aligned
#print axioms Upper.sliceStep_root
end
end ForestMass
end EventObl
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
