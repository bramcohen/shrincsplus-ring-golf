import ReaderPopulation2752
import ReaderPopSuppliers2752
import Uniform2752NonceDrawCharge
import SignLogInstalledGridCarrier2752
import ReaderInstalledCompiled2752

/-! # Installed population gate suppliers (`4.7.1`, `4.7.3.1–3`, `4.7.3.7–9`, `4.7.5.1–3`)

Formalizes `docs/reduction/BlockReview2752.md` and `docs/reduction/AuditJointPopulation2752.md`:
* **§1 (Hit counts, `4.7.3.1–3`)**: `drawDQ`, `drawMidCount`, `drawUp` on any `Draw`, proving
  `hD0`, `hM`, `hA`, `d0`, `m0`, `a0`, plus exact equality
  `drawMids_eq_drawMidCount : drawMids B o r s = drawMidCount B o r s`.
* **§2 (Marker transfer, `4.7.3.7–8`, `4.7.5.1–3`)**: `ReaderAllowance.{count, row, missed, total,
  Inputs, inputs}` discharging block `hKb` and aggregate `hI_pop` on the expanded carrier with
  the exact coefficients `119808` and `3115008 * 2^40`.
* **§3 (Pre-exchange tape link, `4.7.3.9`)**: `tapeEquiv` and `hL_pop_of_template` applying
  `hL_pop_of_preExchange` to `Template.flatten` / `Template.expanded`.
* **§4 (Installed-draw population gate, `4.7.1`, `4.7.5`)**: `gridBounds_of_installedDraw`,
  instantiating `ReaderPopulation2752.gridBounds_of_place_pop` on the concrete constructed
  `B := SignedRow.installedDraw rows Q sites back` (so `G := B.gate`, `hΔ := B.hd`, `hk := B.hk`,
  and `count := carrier_count` are discharged from `SignedRow.installedDraw` and `rep`).

Separate census rows supplying the remaining premises of `gridBounds_of_installedDraw`:
* `4.2` / `4.3.3` / `4.7.2`: `source` (installed source mean bound).
* `4.4`: `eD`, `eM`, `eA`, `hJ`, `budget` (aggregate hit bounds and pointwise row budget).
* `5.3` / `5.7`: `lastWriter`, `fits`, `hIL`, `hI_agg`, `hK_agg` (launch witness and marker count).
* `5.8` / `1.1.1.13.5`: `so`, `signal` (verifier release choice).
* `5.9` / `4.7.3.9`: `hL_pop` (discharged on `P.space (Q - 6)` via `hL_pop_of_template`).
-/

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.PopGate47
open ShrincsGolf Finset OracleComp
open Uniform2754.Compiler
open Uniform2754.Compiler.Tape.Channel (Raw real)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite (Coord)
open Uniform2754.Menu.Transport.QueueSite.Layout (Deep ReaderGateP)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Alias29.U2754.Images (request)
open _root_.Uniform2752.Reader.Prep (Tags)
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000

/-! ## 1. Hit counts (`4.7.3.1–3`) and exact `drawMids` equality -/

theorem ind_nonneg (P : Prop) : (0 : ℚ) ≤ ind P := by
  unfold ind
  split_ifs <;> norm_num

/-- Indicator of a bounded existential is at most the sum of indicators over `Fin N`. -/
theorem ind_exists_le_sum_fin {N : ℕ} (P : ℕ → Prop) :
    ind (∃ i < N, P i) ≤ ∑ i : Fin N, ind (P i.val) := by
  by_cases h : ∃ i < N, P i
  · rcases h with ⟨i, hi, hp⟩
    unfold ind
    rw [if_pos ⟨i, hi, hp⟩]
    have hmem : (⟨i, hi⟩ : Fin N) ∈ (univ : Finset (Fin N)) := mem_univ _
    have hle : (if P i then (1 : ℚ) else 0) ≤ ∑ j : Fin N, if P j.val then (1 : ℚ) else 0 :=
      Finset.single_le_sum (f := fun j : Fin N => if P j.val then (1 : ℚ) else 0)
        (fun j _ => by split_ifs <;> norm_num) hmem
    simpa [if_pos hp] using hle
  · unfold ind
    rw [if_neg h]
    exact sum_nonneg fun j _ => by split_ifs <;> norm_num

section HitCounts
variable {Ω K V : Type} {N : ℕ} {D : Finset Query} (B : Draw Ω K V N D)

/-- Deep/Q hit count per column on an installed `Draw` (`4.7.3.1`). -/
def drawDQ (o : Ω) (r s : Half) : ℚ :=
  if u : B.usable o then
    ∑ i : Fin N, ind (HitDQ (B.layer ⟨o, u⟩) (B.labels ⟨o, u⟩) (B.tree ⟨o, u⟩) (B.suffix ⟨o, u⟩)
      (B.gate ⟨o, u⟩ r s).Q (B.gate ⟨o, u⟩ r s).zavail i.val)
  else 0

/-- Middle hit count per column on an installed `Draw` (`4.7.3.2`). -/
def drawMidCount (o : Ω) (r s : Half) : ℚ :=
  if u : B.usable o then
    ∑ i : Fin N, ind (HitMid (B.layer ⟨o, u⟩) (B.labels ⟨o, u⟩) (B.tree ⟨o, u⟩) (B.suffix ⟨o, u⟩)
      (B.gate ⟨o, u⟩ r s).M (B.gate ⟨o, u⟩ r s).hid i.val)
  else 0

/-- Upper hit count per column on an installed `Draw` (`4.7.3.3`). -/
def drawUp (o : Ω) (r s : Half) : ℚ :=
  if u : B.usable o then
    ∑ i : Fin N, ind (HitUp (B.layer ⟨o, u⟩) (B.labels ⟨o, u⟩) (B.tree ⟨o, u⟩) (B.suffix ⟨o, u⟩)
      (B.gate ⟨o, u⟩ r s).U i.val)
  else 0

theorem drawDQ_nonneg (o : Ω) (r s : Half) : 0 ≤ drawDQ B o r s := by
  unfold drawDQ
  split_ifs
  · exact sum_nonneg fun _ _ => ind_nonneg _
  · exact le_rfl

theorem drawMidCount_nonneg (o : Ω) (r s : Half) : 0 ≤ drawMidCount B o r s := by
  unfold drawMidCount
  split_ifs
  · exact sum_nonneg fun _ _ => ind_nonneg _
  · exact le_rfl

theorem drawUp_nonneg (o : Ω) (r s : Half) : 0 ≤ drawUp B o r s := by
  unfold drawUp
  split_ifs
  · exact sum_nonneg fun _ _ => ind_nonneg _
  · exact le_rfl

theorem drawDQ_ge (ω : {o // B.usable o}) (r s : Half) :
    ind (∃ i < N, HitDQ (B.layer ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (B.gate ω r s).Q (B.gate ω r s).zavail i) ≤ drawDQ B ω.1 r s := by
  unfold drawDQ
  rw [dif_pos ω.2]
  exact ind_exists_le_sum_fin _

theorem drawMidCount_ge (ω : {o // B.usable o}) (r s : Half) :
    ind (∃ i < N, HitMid (B.layer ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (B.gate ω r s).M (B.gate ω r s).hid i) ≤ drawMidCount B ω.1 r s := by
  unfold drawMidCount
  rw [dif_pos ω.2]
  exact ind_exists_le_sum_fin _

theorem drawUp_ge (ω : {o // B.usable o}) (r s : Half) :
    ind (∃ i < N, HitUp (B.layer ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (B.gate ω r s).U i) ≤ drawUp B ω.1 r s := by
  unfold drawUp
  rw [dif_pos ω.2]
  exact ind_exists_le_sum_fin _

/-- Exact equality between `drawMids` (`Uniform2752NonceDrawCharge`) and `drawMidCount` (`HitMid` sum)
on every exterior and key-half pair (`4.7.3.2`, `BlockReview2752.md` §1). -/
theorem drawMids_eq_drawMidCount (o : Ω) (r s : Half) :
    drawMids B o r s = drawMidCount B o r s := by
  unfold drawMids drawMidCount
  split_ifs with u
  · unfold middleCount
    refine sum_congr rfl fun i _ => ?_
    have hiff : (True ∧ Mid (gridServiceP B.layer B.suffix ⟨o, u⟩) (B.tree ⟨o, u⟩) (B.labels ⟨o, u⟩)
        (B.gate ⟨o, u⟩ r s).M (B.gate ⟨o, u⟩ r s).hid i.val) ↔
        HitMid (B.layer ⟨o, u⟩) (B.labels ⟨o, u⟩) (B.tree ⟨o, u⟩) (B.suffix ⟨o, u⟩)
          (B.gate ⟨o, u⟩ r s).M (B.gate ⟨o, u⟩ r s).hid i.val := by
      unfold Mid Ask HitMid gridServiceP
      constructor
      · rintro ⟨_, q, es, r₀, ⟨k, rel, hrun⟩, hmiss, hdec, hhit⟩
        exact ⟨q, k, es, rel, r₀, hrun, hmiss, hdec, hhit⟩
      · rintro ⟨q, k, es, rel, r₀, hrun, hmiss, hdec, hhit⟩
        exact ⟨trivial, q, es, r₀, ⟨k, rel, hrun⟩, hmiss, hdec, hhit⟩
    unfold ind
    rw [if_congr hiff rfl rfl]
  · rfl

theorem drawMids_nonneg (o : Ω) (r s : Half) : 0 ≤ drawMids B o r s := by
  rw [drawMids_eq_drawMidCount]
  exact drawMidCount_nonneg B o r s

theorem drawMids_ge (ω : {o // B.usable o}) (r s : Half) :
    ind (∃ i < N, HitMid (B.layer ω) (B.labels ω) (B.tree ω) (B.suffix ω)
      (B.gate ω r s).M (B.gate ω r s).hid i) ≤ drawMids B ω.1 r s := by
  rw [drawMids_eq_drawMidCount]
  exact drawMidCount_ge B ω r s

end HitCounts

/-! ## 2. Marker transfer (`4.7.3.7–8`, `4.7.5.1–3`) -/

namespace ReaderAllowance
variable {Ω : Type} (live : Ω → Prop) (star mid : Ω → Half → Half → ℚ)

/-- Auxiliary rational marker count `Kc` per column (`BlockReview2752.md` §2). -/
def count (o : Ω) (i j : Half) : ℚ :=
  (star o i j + 119808 * mid o i j + 3115008 * 2^40 * ind (¬ live o)) / 119808

/-- Block row equality (`hKb`, `4.7.5.3`). -/
theorem row (o : Ω) :
    119808 * (∑ i, ∑ j, count live star mid o i j) =
      (∑ i, ∑ j, star o i j) + 119808 * (∑ i, ∑ j, mid o i j) +
      3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ live o) := by
  have card : (Fintype.card Half : ℚ) = 2^128 := by rw [Fintype.card_fin]; norm_cast
  have cell (i j : Half) : 119808 * count live star mid o i j =
      star o i j + 119808 * mid o i j + 3115008 * 2^40 * ind (¬ live o) := by
    unfold count
    ring
  simp only [Finset.mul_sum, cell, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card, Nat.cast_pow, Nat.cast_ofNat]
  ring

variable [Fintype Ω]

theorem missed : (∑ o, ind (¬ live o)) = (Fintype.card {o // ¬ live o} : ℚ) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun z => ¬ live z)]
  have full : (∑ z : {o // ¬ live o}, ind (¬ live z.val)) = ∑ _ : {o // ¬ live o}, (1 : ℚ) :=
    sum_congr rfl (fun z _ => if_pos z.property)
  have zero : (∑ z : {o // ¬ ¬ live o}, ind (¬ live z.val)) = 0 :=
    sum_eq_zero (fun z _ => if_neg z.property)
  rw [full, zero, add_zero, sum_const, card_univ, nsmul_eq_mul, mul_one]

theorem total {ε : ℚ}
    (mass : (Fintype.card {o // ¬ live o} : ℚ) = ε * Fintype.card Ω) :
    119808 * (∑ o, ∑ i, ∑ j, count live star mid o i j) =
      (∑ o, ∑ i, ∑ j, star o i j) + 119808 * (∑ o, ∑ i, ∑ j, mid o i j) +
        3115008 * 2^40 * ε * ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) := by
  rw [mul_sum]
  simp_rw [row live star mid]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, missed live, mass]
  push_cast
  ring

/-- Combined launch-bound (`hI_pop`) and block-bound (`hKb`) supplier (`4.7.3.7–8`, `4.7.5.1`, `4.7.5.3`). -/
def Inputs (I : Ω → Half → Half → Prop) : Prop :=
  (∑ o, ∑ i, ∑ j, ind (I o i j)) ≤
    ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) / 2^1500 +
      119808 * Short2755.Windows.floorQ * (∑ o, ∑ i, ∑ j, count live star mid o i j) ∧
  ∀ o, 119808 * (∑ i, ∑ j, count live star mid o i j) ≤
      (∑ i, ∑ j, star o i j) + 119808 * (∑ i, ∑ j, mid o i j) +
      3115008 * 2^40 * ((2^128 : ℕ) * (2^128 : ℕ) : ℚ) * ind (¬ live o)

theorem inputs {ε : ℚ} (mass : (Fintype.card {o // ¬ live o} : ℚ) = ε * Fintype.card Ω)
    (I : Ω → Half → Half → Prop) {k : ℚ}
    (hi : (∑ o, ∑ i, ∑ j, ind (I o i j)) ≤
      ((Fintype.card Ω : ℚ) * (2^128 * 2^128)) / 2^1500 + 119808 * Short2755.Windows.floorQ * k)
    (hk : 119808 * k ≤ (∑ o, ∑ i, ∑ j, star o i j) + 119808 * (∑ o, ∑ i, ∑ j, mid o i j) +
      3115008 * 2^40 * ε * ((Fintype.card Ω : ℚ) * (2^128 * 2^128))) :
    Inputs live star mid I := by
  refine ⟨hi.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ ?_)),
    fun o => (row live star mid o).le⟩
  · rw [← total live star mid mass] at hk
    exact le_of_mul_le_mul_left hk (by norm_num)
  · unfold Short2755.Windows.floorQ
    positivity

end ReaderAllowance

/-! ## 3. Pre-exchange tape link (`4.7.3.9`) -/

section TapeLink
variable {J Z R K V : Type} [Fintype Z] [DecidableEq J] [Fintype R]
  {F : J → Failures} {T : Tags J Z}
  {a : Adversary SignerLog.sub.sizes} {D : Finset Query}

/-- Pre-exchange tape-factor equivalence `(Rows × Tables × spare) × Tp n ≃ P.space n` (`4.7.3.9`). -/
def tapeEquiv (P : Template K V (eligible F T a D R)) (n : ℕ) :
    (Rows T a D R × Tables D × P.spare) × Tp n ≃ P.space n where
  toFun p := (P.flatten n).symm ((p.1.1, p.1.2.1, p.2), p.1.2.2)
  invFun w :=
    let x := P.flatten n w
    ((x.1.1, x.1.2.1, x.2), x.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Discharges `hL_pop` on `P.space n` from §5.9 pre-exchange tape bounds (`4.7.3.9`, `BlockReview2752.md` §3). -/
theorem hL_pop_of_template (P : Template K V (eligible F T a D R))
    (n : ℕ) (hn : n ≤ 2^127)
    (L : P.space n → Half → Half → Prop)
    (hL_off : ∀ ω i j, ¬ ready F T a D P.aux n ω → ¬ L ω i j)
    (Nonterm : {e : Rows T a D R × Tables D × P.spare // eligible F T a D R e.1} →
      Half → Half → Fin n → Tp n → Prop)
    (PairEv : {e : Rows T a D R × Tables D × P.spare // eligible F T a D R e.1} →
      Half → Half → Fin n → Fin n → Tp n → Prop)
    (hcov : ∀ (e : {e : Rows T a D R × Tables D × P.spare // eligible F T a D R e.1}) i j d,
      L (tapeEquiv P n (e.1, d)) i j →
      (∃ t, Nonterm e i j t d) ∨ ∃ v u : Fin n, v < u ∧ PairEv e i j v u d)
    (hnt : ∀ (e : {e : Rows T a D R × Tables D × P.spare // eligible F T a D R e.1}) i j (t : Fin n),
      (∑ d : Tp n, ind (Nonterm e i j t d)) ≤
        Short2755.Windows.floorQ^2 * (Fintype.card (Tp n) : ℚ))
    (hpair : ∀ (e : {e : Rows T a D R × Tables D × P.spare // eligible F T a D R e.1}) i j
      (v u : Fin n), v < u →
      (∑ d : Tp n, ind (PairEv e i j v u d)) ≤
        Short2755.Windows.floorQ^2 * (h2_2752 + 3 * h3_2752) * (Fintype.card (Tp n) : ℚ)) :
    (∑ ω, ∑ i, ∑ j, ind (L ω i j)) ≤
      ((Fintype.card (P.space n) : ℚ) * (2^128 * 2^128)) *
        (6 * (n : ℚ) * Short2755.Windows.floorQ^2) := by
  have h := hL_pop_of_preExchange (H := 2^128) (N := n)
    (ready F T a D P.aux n) (fun e => eligible F T a D R e.1) (tapeEquiv P n) hn L
    (fun _ _ hu => hu) hL_off Nonterm PairEv hcov hnt hpair
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using h

end TapeLink

/-! ## 4. Concrete `SignedRow.installedDraw` population gate (`4.7.1`, `4.7.5`) -/

/-- Instantiates `ReaderPopulation2752.gridBounds_of_place_pop` on the concrete constructed
`B := SignedRow.installedDraw rows Q sites back` (constructing `G := B.gate` from
`SignedRow.compiled`, `prepare`, `source`, `template`, `expanded`, and `fullGate`, and discharging
`count`, `hΔ`, `hk`, `hD0`, `hM`, `hA`, `d0`, `m0`, `a0`, `hI_pop`, and `hKb`).
Remaining premises are owned by separate census rows: `source` (`4.2`/`4.7.2`), `eD`/`eM`/`eA`/
`hJ`/`budget` (`4.4`), `lastWriter`/`fits`/`hIL`/`hI_agg`/`hK_agg` (`5.3`/`5.7`), `so`/`signal`
(`5.8`/`1.1.1.13.5`), and `hL_pop` (`5.9`/`4.7.3.9`). -/
theorem gridBounds_of_installedDraw {V J Z R : Type} [Fintype Z] [DecidableEq J]
    [Fintype R] [Nonempty R]
    {F : J → Failures} {Tg : Tags J Z} {keys : ProbComp J}
    (rep : Tg.Represents keys)
    {a : Adversary SignerLog.sub.sizes} {D : Finset Query}
    (Q : ℕ) (z : Option Tg.B → Slot (Q - 2))
    (hu : ∀ k, Tg.live k → usable (F k))
    (rows : Member F Tg a D R → SignedRow V)
    [MemberTab (Member F Tg a D R) D]
    (sites : ∀ sk b, request (installationSeed sk) b ∈ D)
    (back : LocalPool (Rows Tg a D R) D (Q - 6) → Half → Half → Tables D)
    (X fee : PairValues (SignedRow.carrier rows Q sites))
    (η : SignedRow.carrier rows Q sites → Half → Half → Prop)
    (source : Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.castQ (gridMean (fun ω a s => fee ω a s + ind (η ω a s))) ≤
      ∑ b, Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.castQ (Tg.w b) * restAt F Tg Q z hu b)
    (pg : Programs SignerLog.sub.sizes) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (Keep I L : SignedRow.carrier rows Q sites → Half → Half → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (Active Fits : {ω // (SignedRow.installedDraw rows Q sites back).usable ω} →
      Half → Half → ℕ → Prop)
    (xsA : {ω // (SignedRow.installedDraw rows Q sites back).usable ω} →
      Half → Half → List _root_.Alias29.U2754.Digest.Answer)
    (yA : {ω // (SignedRow.installedDraw rows Q sites back).usable ω} →
      Half → Half → _root_.Alias29.U2754.Digest.Answer)
    (H0 Z_m Hu : SignedRow.carrier rows Q sites → Half → Half → ℚ)
    (Jx : SignedRow.carrier rows Q sites → ℚ)
    (hX : ∀ (ω : {ω // (SignedRow.installedDraw rows Q sites back).usable ω}) a s,
      X ω.1 a s ≤ ind (Keep ω.1 a s))
    (lastWriter : ∀ (ω : {ω // (SignedRow.installedDraw rows Q sites back).usable ω}) a s,
      Keep ω.1 a s →
      ¬ IGen (key a s)
          (gridServiceP (SignedRow.installedDraw rows Q sites back).layer
            (SignedRow.installedDraw rows Q sites back).suffix ω)
          ((SignedRow.installedDraw rows Q sites back).tree ω)
          ((SignedRow.installedDraw rows Q sites back).labels ω) (Q - 6) →
      (¬ ∃ j < Q - 6, gridIEP (SignedRow.installedDraw rows Q sites back).layer
        (SignedRow.installedDraw rows Q sites back).suffix
        (SignedRow.installedDraw rows Q sites back).tree
        (SignedRow.installedDraw rows Q sites back).labels
        (SignedRow.installedDraw rows Q sites back).gate ω a s j) →
      ∀ i < Q - 6, real pg (key a s)
            (gridDestP (SignedRow.installedDraw rows Q sites back).layer
              (SignedRow.installedDraw rows Q sites back).suffix
              (SignedRow.installedDraw rows Q sites back).tree
              (SignedRow.installedDraw rows Q sites back).labels
              (SignedRow.installedDraw rows Q sites back).gate ω a s)
            (gridServiceP (SignedRow.installedDraw rows Q sites back).layer
              (SignedRow.installedDraw rows Q sites back).suffix ω)
            ((SignedRow.installedDraw rows Q sites back).tree ω) i =
          Run (gridServiceP (SignedRow.installedDraw rows Q sites back).layer
              (SignedRow.installedDraw rows Q sites back).suffix ω)
            ((SignedRow.installedDraw rows Q sites back).tree ω)
            ((SignedRow.installedDraw rows Q sites back).labels ω) i →
        IsSign (gridServiceP (SignedRow.installedDraw rows Q sites back).layer
            (SignedRow.installedDraw rows Q sites back).suffix ω)
          ((SignedRow.installedDraw rows Q sites back).tree ω)
          ((SignedRow.installedDraw rows Q sites back).labels ω) i →
        Active ω a s i →
        ¬ Diff pg (key a s)
          (gridDestP (SignedRow.installedDraw rows Q sites back).layer
            (SignedRow.installedDraw rows Q sites back).suffix
            (SignedRow.installedDraw rows Q sites back).tree
            (SignedRow.installedDraw rows Q sites back).labels
            (SignedRow.installedDraw rows Q sites back).gate ω a s)
          (gridServiceP (SignedRow.installedDraw rows Q sites back).layer
            (SignedRow.installedDraw rows Q sites back).suffix ω)
          ((SignedRow.installedDraw rows Q sites back).tree ω)
          ((SignedRow.installedDraw rows Q sites back).labels ω)
          (Run (gridServiceP (SignedRow.installedDraw rows Q sites back).layer
              (SignedRow.installedDraw rows Q sites back).suffix ω)
            ((SignedRow.installedDraw rows Q sites back).tree ω)
            ((SignedRow.installedDraw rows Q sites back).labels ω) i))
    (fits : ∀ (ω : {ω // (SignedRow.installedDraw rows Q sites back).usable ω}) a s,
      Keep ω.1 a s →
      ¬ IGen (key a s)
          (gridServiceP (SignedRow.installedDraw rows Q sites back).layer
            (SignedRow.installedDraw rows Q sites back).suffix ω)
          ((SignedRow.installedDraw rows Q sites back).tree ω)
          ((SignedRow.installedDraw rows Q sites back).labels ω) (Q - 6) →
      (¬ ∃ j < Q - 6, gridIEP (SignedRow.installedDraw rows Q sites back).layer
        (SignedRow.installedDraw rows Q sites back).suffix
        (SignedRow.installedDraw rows Q sites back).tree
        (SignedRow.installedDraw rows Q sites back).labels
        (SignedRow.installedDraw rows Q sites back).gate ω a s j) →
      ∀ i < Q - 6, IsSign (gridServiceP (SignedRow.installedDraw rows Q sites back).layer
          (SignedRow.installedDraw rows Q sites back).suffix ω)
        ((SignedRow.installedDraw rows Q sites back).tree ω)
        ((SignedRow.installedDraw rows Q sites back).labels ω) i →
        Fits ω a s i)
    (hIL : ∀ (ω : {ω // (SignedRow.installedDraw rows Q sites back).usable ω}) a s,
      ILaunch pg (key a s)
        (gridDestP (SignedRow.installedDraw rows Q sites back).layer
          (SignedRow.installedDraw rows Q sites back).suffix
          (SignedRow.installedDraw rows Q sites back).tree
          (SignedRow.installedDraw rows Q sites back).labels
          (SignedRow.installedDraw rows Q sites back).gate ω a s)
        (gridServiceP (SignedRow.installedDraw rows Q sites back).layer
          (SignedRow.installedDraw rows Q sites back).suffix ω)
        ((SignedRow.installedDraw rows Q sites back).tree ω)
        ((SignedRow.installedDraw rows Q sites back).labels ω) (Q - 6)
        (gridIEP (SignedRow.installedDraw rows Q sites back).layer
          (SignedRow.installedDraw rows Q sites back).suffix
          (SignedRow.installedDraw rows Q sites back).tree
          (SignedRow.installedDraw rows Q sites back).labels
          (SignedRow.installedDraw rows Q sites back).gate ω a s)
        (Active ω a s) (Fits ω a s) → I ω.1 a s)
    (so : ∀ (ω : {ω // (SignedRow.installedDraw rows Q sites back).usable ω}) a s,
      StepsOff pg (key a s)
        (gridDestP (SignedRow.installedDraw rows Q sites back).layer
          (SignedRow.installedDraw rows Q sites back).suffix
          (SignedRow.installedDraw rows Q sites back).tree
          (SignedRow.installedDraw rows Q sites back).labels
          (SignedRow.installedDraw rows Q sites back).gate ω a s)
        (gridServiceP (SignedRow.installedDraw rows Q sites back).layer
          (SignedRow.installedDraw rows Q sites back).suffix ω)
        ((SignedRow.installedDraw rows Q sites back).tree ω)
        ((SignedRow.installedDraw rows Q sites back).labels ω) (fun _ => 1)
        (Keep ω.1 a s)
        (gridIEP (SignedRow.installedDraw rows Q sites back).layer
          (SignedRow.installedDraw rows Q sites back).suffix
          (SignedRow.installedDraw rows Q sites back).tree
          (SignedRow.installedDraw rows Q sites back).labels
          (SignedRow.installedDraw rows Q sites back).gate ω a s)
        (IGen (key a s) (gridServiceP (SignedRow.installedDraw rows Q sites back).layer
          (SignedRow.installedDraw rows Q sites back).suffix ω)
          ((SignedRow.installedDraw rows Q sites back).tree ω)
          ((SignedRow.installedDraw rows Q sites back).labels ω) (Q - 6))
        False (I ω.1 a s ∨ L ω.1 a s) False (η ω.1 a s) P (xsA ω a s) (yA ω a s) (Q - 6))
    (signal : ∀ (ω : {ω // (SignedRow.installedDraw rows Q sites back).usable ω}) a s,
      Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP (SignedRow.installedDraw rows Q sites back).layer
          (SignedRow.installedDraw rows Q sites back).suffix ω)
        ((SignedRow.installedDraw rows Q sites back).tree ω)
        ((SignedRow.installedDraw rows Q sites back).labels ω) (Q - 6) →
      (¬ ∃ j < Q - 6, gridIEP (SignedRow.installedDraw rows Q sites back).layer
        (SignedRow.installedDraw rows Q sites back).suffix
        (SignedRow.installedDraw rows Q sites back).tree
        (SignedRow.installedDraw rows Q sites back).labels
        (SignedRow.installedDraw rows Q sites back).gate ω a s j) →
      (∀ i ≤ Q - 6, real pg (key a s)
            (gridDestP (SignedRow.installedDraw rows Q sites back).layer
              (SignedRow.installedDraw rows Q sites back).suffix
              (SignedRow.installedDraw rows Q sites back).tree
              (SignedRow.installedDraw rows Q sites back).labels
              (SignedRow.installedDraw rows Q sites back).gate ω a s)
            (gridServiceP (SignedRow.installedDraw rows Q sites back).layer
              (SignedRow.installedDraw rows Q sites back).suffix ω)
            ((SignedRow.installedDraw rows Q sites back).tree ω) i =
          Run (gridServiceP (SignedRow.installedDraw rows Q sites back).layer
              (SignedRow.installedDraw rows Q sites back).suffix ω)
            ((SignedRow.installedDraw rows Q sites back).tree ω)
            ((SignedRow.installedDraw rows Q sites back).labels ω) i) →
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P (xsA ω a s) (yA ω a s) →
      η ω.1 a s)
    (hJ : ∀ ω : {ω // (SignedRow.installedDraw rows Q sites back).usable ω},
      (J (states ((SignedRow.installedDraw rows Q sites back).labels ω)
        (gridServiceP (SignedRow.installedDraw rows Q sites back).layer
          (SignedRow.installedDraw rows Q sites back).suffix ω)
        ((SignedRow.installedDraw rows Q sites back).tree ω) (Q - 6)) : ℚ) ≤ Jx ω.1)
    (z0 : ∀ ω a s, 0 ≤ Z_m ω a s) (j0 : ∀ ω, 0 ≤ Jx ω)
    (eD : (∑ ω, ∑ a, ∑ s, drawDQ (SignedRow.installedDraw rows Q sites back) ω a s) ≤
      ∑ ω, ∑ a, ∑ s, H0 ω a s)
    (eM : (∑ ω, ∑ a, ∑ s, drawMids (SignedRow.installedDraw rows Q sites back) ω a s) ≤
      readerGamma * ∑ ω, ∑ a, ∑ s, Z_m ω a s)
    (eA : (∑ ω, ∑ a, ∑ s, drawUp (SignedRow.installedDraw rows Q sites back) ω a s) ≤
      ∑ ω, ∑ a, ∑ s, Hu ω a s)
    (budget : ∀ ω a s, Short2755.Windows.floorQ * Jx ω + H0 ω a s + readerGamma' * Z_m ω a s +
      Hu ω a s + Short2755.Windows.floorQ * drawStars (SignedRow.installedDraw rows Q sites back) ω a s ≤
      fee ω a s)
    {k : ℚ}
    (hI_agg : (∑ ω, ∑ a, ∑ s, ind (I ω a s)) ≤
      ((Fintype.card (SignedRow.carrier rows Q sites) : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * k)
    (hK_agg : 119808 * k ≤
      (∑ ω, ∑ a, ∑ s, drawStars (SignedRow.installedDraw rows Q sites back) ω a s) +
      119808 * (∑ ω, ∑ a, ∑ s, drawMids (SignedRow.installedDraw rows Q sites back) ω a s) +
      3115008 * 2^40 * lostMass F Tg *
        ((Fintype.card (SignedRow.carrier rows Q sites) : ℚ) * (2^128 * 2^128)))
    (hL_pop : (∑ ω, ∑ a, ∑ s, ind (L ω a s)) ≤
      ((Fintype.card (SignedRow.carrier rows Q sites) : ℚ) * (2^128 * 2^128)) *
        (6 * ((Q - 6 : ℕ) : ℚ) * Short2755.Windows.floorQ^2)) :
    GridBounds F Tg Q z hu (SignedRow.installedDraw rows Q sites back).usable X fee η := by
  let P0 := SignedRow.plan (SignedRow.compiled rows Q) sites
  have _ : Nonempty P0.spare := P0.hasSpare
  have _ : Nonempty (SignedRow.carrier rows Q sites) :=
    carrier_nonempty Tg a D P0.aux (Q - 6) rep
  let B := SignedRow.installedDraw rows Q sites back
  have count : (Fintype.card {ω // ¬ B.usable ω} : ℚ) =
      lostMass F Tg * Fintype.card (SignedRow.carrier rows Q sites) :=
    carrier_count F Tg a D P0.aux (Q - 6) rep
  have hallow := ReaderAllowance.inputs B.usable (drawStars B) (drawMids B) count I hI_agg hK_agg
  exact gridBounds_of_place_pop F Tg Q z hu B.usable X fee η count source pg x1
    B.layer B.suffix B.tree B.labels B.gate B.hd B.hk Keep I L P y Active Fits xsA yA
    (drawDQ B) (drawMids B) (drawUp B) H0 Z_m Hu
    (ReaderAllowance.count B.usable (drawStars B) (drawMids B)) (drawStars B) Jx
    hX lastWriter fits hIL so signal
    (drawDQ_ge B) (drawMids_ge B) (drawUp_ge B) hJ
    (drawDQ_nonneg B) (drawMids_nonneg B) (drawUp_nonneg B) z0 j0
    eD eM eA budget hallow.1 hallow.2 hL_pop

#print axioms ind_exists_le_sum_fin
#print axioms drawDQ_ge
#print axioms drawMidCount_ge
#print axioms drawUp_ge
#print axioms drawMids_eq_drawMidCount
#print axioms drawMids_ge
#print axioms ReaderAllowance.row
#print axioms ReaderAllowance.missed
#print axioms ReaderAllowance.total
#print axioms ReaderAllowance.inputs
#print axioms hL_pop_of_template
#print axioms gridBounds_of_installedDraw
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.PopGate47
