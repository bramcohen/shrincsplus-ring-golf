import SignLogInstalledGridCarrier2752

/-! # Posterior kernel decoder and base-preserving row matching permutation (N3 / Risk #6)

Provides:
* `decode_kernel`: clears finite rational denominators of any stochastic kernel
  `K : B → H → X → ℚ` into a uniform finite index `Fin N` (`0 < N`) with exact
  fibre counts `card {s // dec b h s = x} = N * K b h x` (`1.1.1.11.9`).
* `match_rows`: constructs a base-preserving bijection `π : Equiv.Perm E` matching
  any two Boolean eligibility predicates `old` and `fresh` with equal per-base counts.
* `rowBase`, `oldEligible`, `matchedPerm2752`, `matchedTab2752`, and `matchedMove2752`:
  specialization to `Rows T a D R` preserving both `RawTable` (`e.2.1`) and
  `coinAt T a D R e` (`e.2.2.2.1`), supplying `tab u := (π u.val).2.2.1` and the
  coin-preserving embedding `Member F T a D R ↪ Rows T a D R` (`1.1.1.13.3.8.9`).
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000
set_option synthInstance.maxHeartbeats 220000
set_option exponentiation.threshold 550

namespace Uniform2752.Reader.KernelMatch
open Finset ShrincsGolf
open _root_.Alias29.U2752 (SignerLog)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures)
open _root_.Uniform2752.Reader.Prep (Tags)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open scoped Classical BigOperators
noncomputable section

/-! ## 1. Rational posterior kernel decoder (`decode_kernel`) -/

/-- Exact denominator-clearing decoder for any finite rational stochastic kernel
`K : B → H → X → ℚ`: there exists `N > 0` and `dec : B → H → Fin N → X` whose
exact fibre counts are `N * K b h x`. -/
theorem decode_kernel {B H X : Type} [Fintype B] [Fintype H] [Fintype X]
    (K : B → H → X → ℚ)
    (nn : ∀ b h x, 0 ≤ K b h x) (one : ∀ b h, ∑ x, K b h x = 1) :
    ∃ N : ℕ, 0 < N ∧ ∃ dec : B → H → Fin N → X,
      ∀ b h x, (Fintype.card {s : Fin N // dec b h s = x} : ℚ) = N * K b h x := by
  let N : ℕ := ∏ p : B × H × X, (K p.1 p.2.1 p.2.2).den
  have hN : 0 < N := prod_pos fun p _ => Rat.den_pos (K p.1 p.2.1 p.2.2)
  let c : B → H → X → ℕ := fun b h x => (N / (K b h x).den) * (K b h x).num.toNat
  have hc : ∀ b h x, (c b h x : ℚ) = (N : ℚ) * K b h x := by
    intro b h x
    have hdvd : (K b h x).den ∣ N :=
      dvd_prod_of_mem (fun p : B × H × X => (K p.1 p.2.1 p.2.2).den) (mem_univ (b, h, x))
    have hmul : (N / (K b h x).den) * (K b h x).den = N := Nat.div_mul_cancel hdvd
    have hnum_nn : 0 ≤ (K b h x).num := Rat.num_nonneg.mpr (nn b h x)
    have htoNat : ((K b h x).num.toNat : ℚ) = ((K b h x).num : ℚ) := by
      exact_mod_cast Int.toNat_of_nonneg hnum_nn
    have hden_pos : ((K b h x).den : ℚ) ≠ 0 := by exact_mod_cast (Rat.den_pos (K b h x)).ne'
    have hq : K b h x = ((K b h x).num : ℚ) / ((K b h x).den : ℚ) := (Rat.num_div_den _).symm
    calc (c b h x : ℚ)
        = ((N / (K b h x).den : ℕ) : ℚ) * ((K b h x).num.toNat : ℚ) := by
            simp only [c, Nat.cast_mul]
      _ = ((N / (K b h x).den : ℕ) : ℚ) * ((K b h x).num : ℚ) := by rw [htoNat]
      _ = ((N / (K b h x).den : ℕ) : ℚ) * ((K b h x).den : ℚ) *
            (((K b h x).num : ℚ) / ((K b h x).den : ℚ)) := by
            rw [mul_assoc, mul_div_cancel₀ _ hden_pos]
      _ = (N : ℚ) * K b h x := by
            rw [← Nat.cast_mul, hmul, ← hq]
  have hsum : ∀ b h, ∑ x : X, c b h x = N := by
    intro b h
    have hq : ((∑ x : X, c b h x : ℕ) : ℚ) = (N : ℚ) := by
      rw [Nat.cast_sum]
      simp_rw [hc b h]
      rw [← mul_sum, one b h, mul_one]
    exact Nat.cast_injective hq
  let e : ∀ b h, Fin N ≃ Σ x : X, Fin (c b h x) := fun b h =>
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin, Fintype.card_sigma]
      simp_rw [Fintype.card_fin]
      exact (hsum b h).symm)
  refine ⟨N, hN, fun b h s => (e b h s).1, fun b h x => ?_⟩
  have heq : {s : Fin N // (e b h s).1 = x} ≃ Fin (c b h x) :=
    { toFun := fun s => cast (congrArg Fin (congrArg (c b h) s.2)) (e b h s.1).2
      invFun := fun i => ⟨(e b h).symm ⟨x, i⟩, by simp⟩
      left_inv := fun s => by
        apply Subtype.ext
        have hpair : (⟨x, cast (congrArg Fin (congrArg (c b h) s.2)) (e b h s.1).2⟩ :
            Σ y : X, Fin (c b h y)) = e b h s.1 := by
          rcases h : e b h s.1 with ⟨y, j⟩
          have hy : y = x := by simpa [h] using s.2
          subst hy
          rfl
        dsimp only
        rw [hpair, Equiv.symm_apply_apply]
      right_inv := fun i => by
        have h1 : e b h ((e b h).symm ⟨x, i⟩) = ⟨x, i⟩ := (e b h).apply_symm_apply ⟨x, i⟩
        simp [h1] }
  rw [Fintype.card_congr heq, Fintype.card_fin]
  exact hc b h x

/-! ## 2. Base-preserving eligibility matching permutation (`match_rows`) -/

/-- Given two Boolean predicates `old` and `fresh` on a finite type `E` with identical
per-base counts over `base : E → B`, there exists a permutation `π : Equiv.Perm E`
preserving `base` and transporting `old` to `fresh`. -/
theorem match_rows {E B : Type} [Fintype E] (base : E → B)
    (old fresh : E → Bool)
    (same : ∀ b l, Fintype.card {e : E // base e = b ∧ old e = l} =
      Fintype.card {e : E // base e = b ∧ fresh e = l}) :
    ∃ π : Equiv.Perm E, ∀ e, base (π e) = base e ∧ fresh (π e) = old e := by
  let f : ∀ p : B × Bool,
      {e : E // base e = p.1 ∧ old e = p.2} ≃ {e : E // base e = p.1 ∧ fresh e = p.2} :=
    fun p => Fintype.equivOfCardEq (same p.1 p.2)
  let toOld : E ≃ Σ p : B × Bool, {e : E // base e = p.1 ∧ old e = p.2} :=
    { toFun := fun e => ⟨(base e, old e), ⟨e, rfl, rfl⟩⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨b, l⟩, ⟨e, rfl, rfl⟩⟩
        rfl }
  let toFresh : E ≃ Σ p : B × Bool, {e : E // base e = p.1 ∧ fresh e = p.2} :=
    { toFun := fun e => ⟨(base e, fresh e), ⟨e, rfl, rfl⟩⟩
      invFun := fun x => x.2.1
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨b, l⟩, ⟨e, rfl, rfl⟩⟩
        rfl }
  let π : Equiv.Perm E :=
    toOld.trans ((Equiv.sigmaCongrRight f).trans toFresh.symm)
  refine ⟨π, fun e => ?_⟩
  exact (f (base e, old e) ⟨e, rfl, rfl⟩).2

/-! ## 3. Specialization to `Rows T a D R` (`matchedPerm2752`, `matchedTab2752`) -/

section RowsMatch
variable {J Z : Type} [Fintype Z] [DecidableEq J]
  (F : J → Failures) (T : Tags J Z)
  (a : Adversary SignerLog.sub.sizes) (D : Finset Query) (R : Type)

/-- The base projection on `Rows T a D R`, preserving both the raw-table ticket `e.2.1`
and the private-coin ticket `e.2.2.2.1`. -/
def rowBase (e : Rows T a D R) := (e.2.1, e.2.2.2.1)

/-- The old-ticket Boolean eligibility indicator on `Rows T a D R`. -/
def oldEligible (e : Rows T a D R) : Bool :=
  decide (eligible F T a D R e)

variable [Fintype R]

/-- The base-preserving matching permutation `π : Equiv.Perm (Rows T a D R)`
for any fresh eligibility predicate with matching per-base counts. -/
def matchedPerm2752 (fresh : Rows T a D R → Bool)
    (same : ∀ b l,
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ oldEligible F T a D R e = l} =
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ fresh e = l}) :
    Equiv.Perm (Rows T a D R) :=
  Classical.choose (match_rows (rowBase T a D R) (oldEligible F T a D R) fresh same)

theorem matchedPerm2752_spec (fresh : Rows T a D R → Bool)
    (same : ∀ b l,
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ oldEligible F T a D R e = l} =
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ fresh e = l})
    (e : Rows T a D R) :
    rowBase T a D R (matchedPerm2752 F T a D R fresh same e) = rowBase T a D R e ∧
    fresh (matchedPerm2752 F T a D R fresh same e) = oldEligible F T a D R e :=
  Classical.choose_spec (match_rows (rowBase T a D R) (oldEligible F T a D R) fresh same) e

theorem matchedPerm2752_raw (fresh : Rows T a D R → Bool)
    (same : ∀ b l,
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ oldEligible F T a D R e = l} =
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ fresh e = l})
    (e : Rows T a D R) :
    (matchedPerm2752 F T a D R fresh same e).2.1.1 = e.2.1.1 := by
  have h := (matchedPerm2752_spec F T a D R fresh same e).1
  exact congrArg (fun p => p.1.1) h

theorem matchedPerm2752_coin (fresh : Rows T a D R → Bool)
    (same : ∀ b l,
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ oldEligible F T a D R e = l} =
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ fresh e = l})
    (e : Rows T a D R) :
    coinAt T a D R (matchedPerm2752 F T a D R fresh same e) = coinAt T a D R e := by
  have h := (matchedPerm2752_spec F T a D R fresh same e).1
  have h2 : (matchedPerm2752 F T a D R fresh same e).2.2.2.1 = e.2.2.2.1 :=
    congrArg Prod.snd h
  simp only [coinAt, privateTape, h2]

theorem matchedPerm2752_fresh_live (fresh : Rows T a D R → Bool)
    (same : ∀ b l,
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ oldEligible F T a D R e = l} =
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ fresh e = l})
    (u : Member F T a D R) :
    fresh (matchedPerm2752 F T a D R fresh same u.val) = true := by
  rw [(matchedPerm2752_spec F T a D R fresh same u.val).2, oldEligible, decide_eq_true_eq]
  exact u.property

/-- Transported ordinary background table `tab u := (π u.val).2.2.1` on `Member F T a D R`. -/
def matchedTab2752 (fresh : Rows T a D R → Bool)
    (same : ∀ b l,
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ oldEligible F T a D R e = l} =
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ fresh e = l})
    (u : Member F T a D R) : Tables D :=
  (matchedPerm2752 F T a D R fresh same u.val).2.2.1

/-- Coin-preserving embedding `Member F T a D R ↪ Rows T a D R` induced by `matchedPerm2752`,
ready for `prescribed_of_transport`. -/
def matchedMove2752 (fresh : Rows T a D R → Bool)
    (same : ∀ b l,
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ oldEligible F T a D R e = l} =
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ fresh e = l}) :
    Member F T a D R ↪ Rows T a D R where
  toFun u := matchedPerm2752 F T a D R fresh same u.val
  inj' u v h := Subtype.ext ((matchedPerm2752 F T a D R fresh same).injective h)

theorem matchedMove2752_coin (fresh : Rows T a D R → Bool)
    (same : ∀ b l,
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ oldEligible F T a D R e = l} =
      Fintype.card {e : Rows T a D R // rowBase T a D R e = b ∧ fresh e = l})
    (u : Member F T a D R) :
    coinAt T a D R (matchedMove2752 F T a D R fresh same u) = coinAt T a D R u.val :=
  matchedPerm2752_coin F T a D R fresh same u.val

end RowsMatch

#print axioms decode_kernel
#print axioms match_rows
#print axioms matchedPerm2752_spec
#print axioms matchedPerm2752_raw
#print axioms matchedPerm2752_coin
#print axioms matchedPerm2752_fresh_live
#print axioms matchedTab2752
#print axioms matchedMove2752_coin

end
end Uniform2752.Reader.KernelMatch
