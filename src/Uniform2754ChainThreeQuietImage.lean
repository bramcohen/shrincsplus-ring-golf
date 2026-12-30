import Uniform2754ChainThreeQuietEntry

/-!
New module (no old counterpart). Item (5), part 2: the near label through the encoded image
(`docs/reduction/ThreeQuiet2752.md`, "Encoded near"; `docs/reduction/ThreeGridChanges.md` §2,
`nearImageSeed`). These are cost accounting lemmas for the revised credit chain.

* `siblingReleased`: a path at the sibling `Sibling w t` at date `t+1` is released from `w`
  with radius one (relative site `1 − 2·(w.dir t)`).
* `motionCode`: a tape whose first `t` turns spell `r < 2^t` (most significant first) moves a
  site `x` to `2^m·x + ⌊r/2^(t−m)⌋` modulo 2049 after `m ≤ t` steps.
* `codedSite`: the start `(y − r)·1025^t` modulo 2049 reaches `y` at date `t`, since
  `2·1025 ≡ 1`.
* `imageSeed t y r c b x`: the encoded image of Changes §2. Origin `(y − r)·1025^t`, first `t`
  turns spell `r`, turns `t..c` are `b`, and later turns are those of `x`. `nearImage` is
  `nearImageSeed` with `y = Sibling (goal 0 T) j`, `b = bitAt T j`, `c = t + near s` and rank
  `r` among the prefix codes of `S₀` (`imageRank`).
* `imageAtSibling`, `imageReleased`: for `r < 2^t` the image path is at `y` at `t`, so it is
  released with radius one from `goal 0 T` at `j+1`.
* `releasedMove`, `imageQuiet`: release moves to shifted paths and targets (only sites at
  `j+1` are read). So the shifted image paths are quiet at `alignedStart j`, and at
  `alignedStart j + 4` when `remaining j = 0` (`Grant.releasedQuiet`).

Hypotheses. `imageQuiet` needs `j ≤ 27` and the rank bound `r < 2^(j+1)`. The rank bound is the
count in Changes §2: there are at most `⌈64·2^c/2049⌉ ≤ 2^t` prefix codes. For `nearImage` it is
the named premise `rankSmall`, `imageRank … < 2^(j+1)`. It holds when `S₀` has at most `2^(j+1)`
distinct prefix codes, for example for a support of size at most `2^(j+1)`, so it is
satisfiable. How the image enters the comparison tail and the fee (Changes §2, Gone) is not here.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}

namespace Project

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierEncode Paired
open Coins CarrierEvent CarrierEncode.OwnerCode
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix

/-- A path at the sibling is released from the target with radius one. -/
theorem siblingReleased {a w : Contacts.Path} {t : ℕ} (h : a.site (t+1) = Sibling w t) :
    Released a w (t+1) 1 := by
  refine ⟨((!w.dir t).toNat:ℤ) - (w.dir t).toNat,?_,?_,?_,?_⟩
  · rw [h,w.follows t]
    unfold Geometry.same Sibling
    cases w.dir t <;> simp only [_root_.Short2755.Primary.RootGame.Alias29.step,Bool.not_false,Bool.not_true,Bool.toNat_true,
      Bool.toNat_false] <;> omega
  all_goals cases w.dir t <;> simp

theorem stepModEq (x : Site) (b : Bool) :
    ((_root_.Short2755.Primary.RootGame.Alias29.step x b).val : ℤ) ≡ 2 * x.val + b.toNat [ZMOD 2049] := by
  unfold Int.ModEq
  simp only [_root_.Short2755.Primary.RootGame.Alias29.step]
  omega

theorem halfStep (r k : ℕ) : r / 2^k = 2 * (r / 2^(k+1)) + r / 2^k % 2 := by
  have e : r / 2^(k+1) = r / 2^k / 2 := by rw [pow_succ,Nat.div_div_eq_div_mul]
  rw [e]
  generalize r / 2^k = q
  omega

theorem bitVal (q : ℕ) : (decide (q % 2 = 1)).toNat = q % 2 := by
  rcases Nat.mod_two_eq_zero_or_one q with h|h <;> simp [h]

/-- **motionCode**: the first `t` turns spell `r`. -/
theorem motionCode (T : Coins.Tape) (x : Site) {r t : ℕ}
    (bits : ∀ d < t, Coins.bitAt T d = decide (r / 2^(t-1-d) % 2 = 1)) (hr : r < 2^t) :
    ∀ m ≤ t, ((Coins.motion T x m).val : ℤ) ≡
      (2:ℤ)^m * (x.val:ℤ) + ((r / 2^(t-m) : ℕ) : ℤ) [ZMOD 2049] := by
  intro m
  induction m with
  | zero =>
    intro _
    have e : r / 2^(t-0) = 0 := Nat.div_eq_of_lt (by simpa using hr)
    rw [e]
    simp only [Coins.motion,pow_zero,one_mul,Nat.cast_zero,add_zero]
    rfl
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    rw [Coins.motion]
    refine (stepModEq _ _).trans ?_
    rw [bits m (by omega),bitVal]
    have hs : r / 2^(t-1-m) = 2 * (r / 2^(t-m)) + r / 2^(t-1-m) % 2 := by
      have h := halfStep r (t-1-m)
      rwa [show t-1-m+1 = t-m by omega] at h
    rw [show t-(m+1) = t-1-m by omega]
    have step2 : 2 * ((Coins.motion T x m).val : ℤ) + ((r / 2^(t-1-m) % 2 : ℕ) : ℤ) ≡
        2 * ((2:ℤ)^m * (x.val:ℤ) + ((r / 2^(t-m) : ℕ) : ℤ)) + ((r / 2^(t-1-m) % 2 : ℕ) : ℤ)
          [ZMOD 2049] := (ih'.mul_left 2).add_right _
    refine step2.trans ?_
    unfold Int.ModEq
    congr 1
    conv_rhs => rw [hs]
    push_cast
    ring

/-- **codedSite**: the coded start reaches `y` at date `t`. -/
theorem codedSite (T : Coins.Tape) (y : Site) {r t : ℕ}
    (bits : ∀ d < t, Coins.bitAt T d = decide (r / 2^(t-1-d) % 2 = 1)) (hr : r < 2^t) :
    Coins.motion T (siteAt (((y.val:ℤ) - r) * 1025^t)) t = y := by
  have h0 := motionCode T (siteAt (((y.val:ℤ) - r) * 1025^t)) bits hr t le_rfl
  rw [Nat.sub_self,pow_zero,Nat.div_one] at h0
  have hz : (((siteAt (((y.val:ℤ) - r) * 1025^t)).val : ℕ) : ℤ) =
      (((y.val:ℤ) - r) * 1025^t) % 2049 := by
    simp only [siteAt]
    exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))
  have e1 : (2:ℤ)^t * ((((y.val:ℤ) - r) * 1025^t) % 2049) + r ≡
      (2:ℤ)^t * (((y.val:ℤ) - r) * 1025^t) + r [ZMOD 2049] :=
    ((Int.mod_modEq _ 2049).mul_left _).add_right _
  have e2 : (2:ℤ)^t * (((y.val:ℤ) - r) * 1025^t) + r = (2050:ℤ)^t * ((y.val:ℤ) - r) + r := by
    rw [show (2050:ℤ) = 2*1025 by norm_num,mul_pow]
    ring
  have e3 : (2050:ℤ)^t ≡ 1 [ZMOD 2049] := by
    have b : (2050:ℤ) ≡ 1 [ZMOD 2049] := by unfold Int.ModEq; norm_num
    simpa using b.pow t
  have e4 : (2050:ℤ)^t * ((y.val:ℤ) - r) + r ≡ 1 * ((y.val:ℤ) - r) + r [ZMOD 2049] :=
    (e3.mul_right _).add_right _
  rw [e2] at e1
  rw [hz] at h0
  have key := h0.trans (e1.trans e4)
  rw [one_mul,sub_add_cancel] at key
  apply Fin.ext
  unfold Int.ModEq at key
  have := (Coins.motion T (siteAt (((y.val:ℤ) - r) * 1025^t)) t).isLt
  have := y.isLt
  omega

/-- The encoded image seed (Changes §2). -/
def imageSeed (t : ℕ) (y : Site) (r c : ℕ) (b : Bool) (x : Seed) : Seed :=
  (siteAt (((y.val:ℤ) - r) * 1025^t), fun l =>
    if 45 - l.val < t then decide (r / 2^(t-1-(45-l.val)) % 2 = 1)
    else if 45 - l.val ≤ c then b else x.2 l)

theorem imageBits {t : ℕ} (ht : t ≤ 46) (y : Site) (r c : ℕ) (b : Bool) (x : Seed) :
    ∀ d < t, Coins.bitAt (imageSeed t y r c b x).2 d = decide (r / 2^(t-1-d) % 2 = 1) := by
  intro d hd
  have e : 45 - (45 - d) = d := by omega
  simp only [Coins.bitAt,imageSeed,e,if_pos hd]

/-- **imageAtSibling**: the image path is at `y` at date `t`. -/
theorem imageAtSibling {t : ℕ} (ht : t ≤ 46) (y : Site) {r : ℕ} (hr : r < 2^t) (c : ℕ) (b : Bool)
    (x : Seed) : (play (imageSeed t y r c b x)).site t = y :=
  codedSite _ y (imageBits ht y r c b x) hr

/-- Prefix codes of Changes §2. -/
def prefixCode (c : ℕ) (x : Seed) : ℕ :=
  x.1.val * 2^c + ∑ d ∈ Finset.range c, (Coins.bitAt x.2 d).toNat * 2^(c-1-d)

/-- The rank of `x` among the prefix codes of `S₀`. -/
def imageRank (c : ℕ) (S₀ : Finset Seed) (x : Seed) : ℕ :=
  ((S₀.image (prefixCode c)).filter (· < prefixCode c x)).card

/-- `nearImageSeed` of Changes §2. -/
def nearImage (j : Fin 44) (s : Fin 3) (T : Directions) (S₀ : Finset Seed) (x : Seed) : Seed :=
  imageSeed (j.val+1) (Sibling (goal 0 T) j.val)
    (imageRank (j.val+1+Ordinary2754.Triple.near s) S₀ x)
    (j.val+1+Ordinary2754.Triple.near s) (Coins.bitAt T j.val) x

/-- **imageReleased**: the image is released with radius one from `goal 0 T` at `j+1`. -/
theorem imageReleased (T : Directions) {r : ℕ} (hr : r < 2^(j.val+1)) (c : ℕ) (b : Bool)
    (x : Seed) :
    Released (play (imageSeed (j.val+1) (Sibling (goal 0 T) j.val) r c b x)) (goal 0 T)
      (j.val+1) 1 :=
  siblingReleased (imageAtSibling (by omega) _ hr c b x)

theorem releasedMove {a a' w w' : Contacts.Path} {t ρ : ℕ}
    (ha : a'.site t = a.site t) (hw : w'.site t = w.site t) (h : Released a w t ρ) :
    Released a' w' t ρ := by
  unfold Released
  rw [ha,hw]
  exact h

/-- **imageQuiet**: shifted image paths are quiet at the aligned start, and four later when
`remaining j = 0`. -/
theorem imageQuiet (hj : j.val ≤ 27) (T : Directions) {r : ℕ} (hr : r < 2^(j.val+1)) (c : ℕ)
    (b : Bool) (x : Seed) (e e' : Coins.Pair) :
    let a := play (rotate (imageSeed (j.val+1) (Sibling (goal 0 T) j.val) r c b x) e)
    ¬Coins.Account.near a (goal 0 (swapEnds T e')) (alignedStart j) ∧
      (remaining j = 0 → ¬Coins.Account.near a (goal 0 (swapEnds T e')) (alignedStart j + 4)) :=
  releasedQuiet hj (releasedMove (playSite _ e (by omega)) (goalSite T e' (by norm_num) (by omega))
    (imageReleased T hr c b x))

/-- `imageQuiet` for `nearImage`, under the rank bound. -/
theorem nearImageQuiet (hj : j.val ≤ 27) (T : Directions) (S₀ : Finset Seed) (x : Seed)
    (rankSmall : imageRank (j.val+1+Ordinary2754.Triple.near s) S₀ x < 2^(j.val+1))
    (e e' : Coins.Pair) :
    ¬Coins.Account.near (play (rotate (nearImage j s T S₀ x) e)) (goal 0 (swapEnds T e'))
        (alignedStart j) ∧
      (remaining j = 0 → ¬Coins.Account.near (play (rotate (nearImage j s T S₀ x) e))
        (goal 0 (swapEnds T e')) (alignedStart j + 4)) :=
  imageQuiet hj T rankSmall _ _ x e e'

#print axioms siblingReleased
#print axioms motionCode
#print axioms codedSite
#print axioms imageAtSibling
#print axioms imageReleased
#print axioms imageQuiet
#print axioms nearImageQuiet

end Project
end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
