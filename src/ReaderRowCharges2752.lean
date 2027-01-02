import ReaderLiveFees2752
import ReaderPopGate47_2752

/-! # Reader charges on reference rows (`1.1.1.13.7`, `1.1.1.13.7.1–20`)

Formalizes `docs/reduction/RowCharges2752.md` and `docs/reduction/AuditJointPopulation2752.md`:
* `hitsOn`, `hitsOn_spec`, `hitsOn_eq_sum_fin`: bounded hit-count sums on `range n`.
* `onUsable`, `onUsable_spec`, `onUsable_neg`: extension by zero off usability.
* `budget_of_paid`: pointwise five-term budget with inactive step fees (avoiding default rows).
* `rowD0`, `rowM`, `rowA`, `rowH0`, `rowZ`, `rowHu`, `rowStar`, `rowJx`, `rowKc`: the nine row
  charges extended by zero off usability (with `rowKc` carrying the `26 * 2^40` unusable
  correction via `ReaderAllowance.count`), discharging `hD0`, `hM`, `hA`, `hJ`, `d0`, `m0`, `a0`,
  `z0`, `j0`, `budget`, `hI_pop`, and `hKb`.
* `gridBounds_of_rowCharges`: combines the population comparisons and pointwise bill on the same
  inverse member with zero charges off usability into `ReaderCharge.GridBounds`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000
set_option exponentiation.threshold 10000

namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
open ShrincsGolf Finset
open Uniform2754.Compiler (Raw real)
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (actionTable2752)
open Uniform2754.Menu (Label)
open Uniform2754.Menu.Transport.QueueSite (Coord)
open Uniform2754.Compiler.Channel (states)
open Short2755.Primary.RootGame.CellChoice.Build.KeyTail (Failures usable)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge
open _root_.Uniform2752.Reader.Prep (Tags)
open scoped Classical BigOperators
noncomputable section

/-! ## 1. Hit counts and usability extension (`1.1.1.13.7.1–3`, `1.1.1.13.7.10–18`) -/

/-- Sum of indicators of `P i` for `i < n`. -/
def hitsOn (n : ℕ) (P : ℕ → Prop) : ℚ :=
  ∑ i ∈ range n, ind (P i)

theorem hitsOn_spec (n : ℕ) (P : ℕ → Prop) :
    0 ≤ hitsOn n P ∧ ind (∃ i < n, P i) ≤ hitsOn n P := by
  refine ⟨sum_nonneg fun _ _ => ind_nonneg _, ?_⟩
  by_cases h : ∃ i < n, P i
  · obtain ⟨i, hi, hp⟩ := h
    have hmem : i ∈ range n := mem_range.mpr hi
    have hle := Finset.single_le_sum (f := fun j => ind (P j))
      (fun j _ => ind_nonneg _) hmem
    unfold ind at hle ⊢
    rw [if_pos ⟨i, hi, hp⟩]
    rw [if_pos hp] at hle
    exact hle
  · unfold ind
    rw [if_neg h]
    exact sum_nonneg fun _ _ => ind_nonneg _

theorem hitsOn_eq_sum_fin (n : ℕ) (P : ℕ → Prop) :
    hitsOn n P = ∑ i : Fin n, ind (P i.val) :=
  (Fin.sum_univ_eq_sum_range (fun i => ind (P i)) n).symm

/-- Extend a quantity defined on usable rows by zero off usability. -/
def onUsable {Ω : Type} (Us : Ω → Prop) (g : {r // Us r} → ℚ) (r : Ω) : ℚ :=
  if h : Us r then g ⟨r, h⟩ else 0

theorem onUsable_spec {Ω : Type} (Us : Ω → Prop) (g : {r // Us r} → ℚ)
    (hg : ∀ r, 0 ≤ g r) :
    (∀ r, 0 ≤ onUsable Us g r) ∧ ∀ r : {r // Us r}, onUsable Us g r.val = g r := by
  refine ⟨fun r => ?_, fun r => ?_⟩
  · unfold onUsable
    split_ifs with h
    · exact hg ⟨r, h⟩
    · exact le_rfl
  · unfold onUsable
    rw [dif_pos r.2]

theorem onUsable_neg {Ω : Type} (Us : Ω → Prop) (g : {r // Us r} → ℚ) {r : Ω}
    (hr : ¬ Us r) : onUsable Us g r = 0 := by
  unfold onUsable
  rw [dif_neg hr]

/-! ## 2. Pointwise budget with inactive fees (`RowCharges2752.md` §2) -/

/-- Pointwise five-term budget with inactive step fees (avoids charging a default row when
`kind i = none`). -/
theorem budget_of_paid (n : ℕ) (kind : ℕ → Option LiveKind)
    (paid : ℕ → ℚ) (fee : ℚ)
    (active : ∀ i < n, ∀ k, kind i = some k → (actionTable2752 k.row).fee ≤ paid i)
    (idle : ∀ i < n, kind i = none → 0 ≤ paid i)
    (total : (∑ i ∈ range n, paid i) ≤ fee) :
    Short2755.Windows.floorQ * liveJ kind n + liveH0 kind n +
      readerGamma' * liveZ kind n + liveHu kind n +
      Short2755.Windows.floorQ * liveStar kind n ≤ fee := by
  have e : Short2755.Windows.floorQ * liveJ kind n + liveH0 kind n + readerGamma' * liveZ kind n +
      liveHu kind n + Short2755.Windows.floorQ * liveStar kind n =
      ∑ i ∈ range n, stepCharge (kind i) := by
    simp only [liveJ, liveH0, liveZ, liveHu, liveStar, kindCount, Finset.mul_sum, stepCharge_split,
      Finset.sum_add_distrib]
  rw [e]
  refine (Finset.sum_le_sum fun i hi => ?_).trans total
  have hi' := Finset.mem_range.mp hi
  cases hk : kind i with
  | none =>
    simp only [stepCharge]
    exact idle i hi' hk
  | some k =>
    simp only [stepCharge]
    exact (charge_le_row k).trans (active i hi' k hk)

theorem liveZ_nonneg (kind : ℕ → Option LiveKind) (n : ℕ) : 0 ≤ liveZ kind n :=
  sum_nonneg fun _ _ => ind_nonneg _

/-! ## 3. Reference row charges and joint population assembly (`1.1.1.13.7`) -/

section RowCharges
variable {sz : Sizes} {K V Ω₀ : Type} (Us : Ω₀ → Prop) (n : ℕ)
  (Δω : {ω // Us ω} → Deep sz K) (dω : {ω // Us ω} → Tp n)
  (tω : {ω // Us ω} → Raw sz Bool) (xω : {ω // Us ω} → K × Coord → Label)
  (G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateP sz K V)
  (kind : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Option LiveKind)

/-- `D0`: `HitDQ` indicator sum extended by zero off usability (`1.1.1.13.7.1`). -/
def rowD0 (ω : Ω₀) (a s : Fin (2^128)) : ℚ :=
  onUsable Us (fun r => hitsOn n (fun i =>
    HitDQ (Δω r) (xω r) (tω r) (dω r) (G r a s).Q (G r a s).zavail i)) ω

/-- `M`: `HitMid` indicator sum extended by zero off usability (`1.1.1.13.7.2`). -/
def rowM (ω : Ω₀) (a s : Fin (2^128)) : ℚ :=
  onUsable Us (fun r => hitsOn n (fun i =>
    HitMid (Δω r) (xω r) (tω r) (dω r) (G r a s).M (G r a s).hid i)) ω

/-- `A`: `HitUp` indicator sum extended by zero off usability (`1.1.1.13.7.3`). -/
def rowA (ω : Ω₀) (a s : Fin (2^128)) : ℚ :=
  onUsable Us (fun r => hitsOn n (fun i =>
    HitUp (Δω r) (xω r) (tω r) (dω r) (G r a s).U i)) ω

/-- `H0`: `liveH0` of selected kinds on usable rows, zero off usability (`1.1.1.13.7.4`). -/
def rowH0 (ω : Ω₀) (a s : Fin (2^128)) : ℚ :=
  onUsable Us (fun r => liveH0 (kind r a s) n) ω

/-- `Z`: `liveZ` of selected kinds on usable rows, zero off usability (`1.1.1.13.7.5`). -/
def rowZ (ω : Ω₀) (a s : Fin (2^128)) : ℚ :=
  onUsable Us (fun r => liveZ (kind r a s) n) ω

/-- `Hu`: `liveHu` of selected kinds on usable rows, zero off usability (`1.1.1.13.7.6`). -/
def rowHu (ω : Ω₀) (a s : Fin (2^128)) : ℚ :=
  onUsable Us (fun r => liveHu (kind r a s) n) ω

/-- `star`: `liveStar` of selected kinds on usable rows, zero off usability (`1.1.1.13.7.8`). -/
def rowStar (ω : Ω₀) (a s : Fin (2^128)) : ℚ :=
  onUsable Us (fun r => liveStar (kind r a s) n) ω

/-- `Jx`: cast of `J` of suffix states extended by zero off usability (`1.1.1.13.7.9`). -/
def rowJx (ω : Ω₀) : ℚ :=
  onUsable Us (fun r => (J (states (xω r) (gridServiceP Δω dω r) (tω r) n) : ℚ)) ω

/-- `Kc`: auxiliary allowance count including the `26 * 2^40` unusable correction (`1.1.1.13.7.7`). -/
def rowKc (ω : Ω₀) (a s : Fin (2^128)) : ℚ :=
  _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.PopGate47.ReaderAllowance.count Us (rowStar Us n kind) (rowM Us n Δω dω tω xω G) ω a s

theorem rowD0_nonneg (ω : Ω₀) (a s : Fin (2^128)) : 0 ≤ rowD0 Us n Δω dω tω xω G ω a s :=
  (onUsable_spec Us _ (fun _ => (hitsOn_spec n _).1)).1 ω

theorem rowM_nonneg (ω : Ω₀) (a s : Fin (2^128)) : 0 ≤ rowM Us n Δω dω tω xω G ω a s :=
  (onUsable_spec Us _ (fun _ => (hitsOn_spec n _).1)).1 ω

theorem rowA_nonneg (ω : Ω₀) (a s : Fin (2^128)) : 0 ≤ rowA Us n Δω dω tω xω G ω a s :=
  (onUsable_spec Us _ (fun _ => (hitsOn_spec n _).1)).1 ω

theorem rowZ_nonneg (ω : Ω₀) (a s : Fin (2^128)) : 0 ≤ rowZ Us n kind ω a s :=
  (onUsable_spec Us _ (fun r => liveZ_nonneg (kind r a s) n)).1 ω

theorem rowJx_nonneg (ω : Ω₀) : 0 ≤ rowJx Us n Δω dω tω xω ω :=
  (onUsable_spec Us _ (fun _ => Nat.cast_nonneg _)).1 ω

theorem rowD0_ge (ω : {ω // Us ω}) (a s : Fin (2^128)) :
    ind (∃ i < n, HitDQ (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).Q (G ω a s).zavail i) ≤
      rowD0 Us n Δω dω tω xω G ω.1 a s := by
  unfold rowD0
  rw [(onUsable_spec Us _ (fun _ => (hitsOn_spec n _).1)).2 ω]
  exact (hitsOn_spec n _).2

theorem rowM_ge (ω : {ω // Us ω}) (a s : Fin (2^128)) :
    ind (∃ i < n, HitMid (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).M (G ω a s).hid i) ≤
      rowM Us n Δω dω tω xω G ω.1 a s := by
  unfold rowM
  rw [(onUsable_spec Us _ (fun _ => (hitsOn_spec n _).1)).2 ω]
  exact (hitsOn_spec n _).2

theorem rowA_ge (ω : {ω // Us ω}) (a s : Fin (2^128)) :
    ind (∃ i < n, HitUp (Δω ω) (xω ω) (tω ω) (dω ω) (G ω a s).U i) ≤
      rowA Us n Δω dω tω xω G ω.1 a s := by
  unfold rowA
  rw [(onUsable_spec Us _ (fun _ => (hitsOn_spec n _).1)).2 ω]
  exact (hitsOn_spec n _).2

theorem rowJx_ge (ω : {ω // Us ω}) :
    (J (states (xω ω) (gridServiceP Δω dω ω) (tω ω) n) : ℚ) ≤ rowJx Us n Δω dω tω xω ω.1 := by
  unfold rowJx
  rw [(onUsable_spec Us _ (fun _ => Nat.cast_nonneg _)).2 ω]
  exact le_rfl

/-- Pointwise budget on every row (usable via `budget_of_paid` and `liveJ = Jx`, unusable via
zero charges and `0 ≤ fee`). -/
theorem rowBudget (fee : Ω₀ → Fin (2^128) → Fin (2^128) → ℚ)
    (paid : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → ℚ)
    (hJeq : ∀ (ω : {ω // Us ω}) a s,
      liveJ (kind ω a s) n = (J (states (xω ω) (gridServiceP Δω dω ω) (tω ω) n) : ℚ))
    (active : ∀ (ω : {ω // Us ω}) a s, ∀ i < n, ∀ k, kind ω a s i = some k →
      (actionTable2752 k.row).fee ≤ paid ω a s i)
    (idle : ∀ (ω : {ω // Us ω}) a s, ∀ i < n, kind ω a s i = none → 0 ≤ paid ω a s i)
    (total : ∀ (ω : {ω // Us ω}) a s, (∑ i ∈ range n, paid ω a s i) ≤ fee ω.1 a s)
    (fee_off : ∀ ω a s, ¬ Us ω → 0 ≤ fee ω a s)
    (ω : Ω₀) (a s : Fin (2^128)) :
    Short2755.Windows.floorQ * rowJx Us n Δω dω tω xω ω +
      rowH0 Us n kind ω a s + readerGamma' * rowZ Us n kind ω a s +
      rowHu Us n kind ω a s + Short2755.Windows.floorQ * rowStar Us n kind ω a s ≤
      fee ω a s := by
  by_cases hu : Us ω
  · let r : {ω // Us ω} := ⟨ω, hu⟩
    simp only [rowJx, rowH0, rowZ, rowHu, rowStar, onUsable, dif_pos hu]
    rw [← hJeq r a s]
    exact budget_of_paid n (kind r a s) (paid r a s) (fee ω a s)
      (active r a s) (idle r a s) (total r a s)
  · unfold rowJx rowH0 rowZ rowHu rowStar onUsable
    simp only [dif_neg hu, mul_zero, add_zero]
    exact fee_off ω a s hu

end RowCharges

/-- Combines the population comparisons and pointwise bill on the same inverse member, with zero
charges off usability, into `ReaderCharge.GridBounds` (`1.1.1.13.7`). -/
theorem gridBounds_of_rowCharges {sz : Sizes} {K V K₀ Z₀ : Type}
    [Fintype Z₀] [DecidableEq K₀]
    (F : K₀ → Failures) (Tg : Tags K₀ Z₀) (Q : ℕ) (z : Option Tg.B → Slot (Q - 2))
    (hu : ∀ k, Tg.live k → usable (F k))
    {Ω₀ : Type} [Fintype Ω₀] [Nonempty Ω₀] (Us : Ω₀ → Prop)
    (X fee : PairValues Ω₀) (η : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (count : (Fintype.card {ω // ¬ Us ω} : ℚ) = lostMass F Tg * Fintype.card Ω₀)
    (source : Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.castQ (gridMean (fun ω a s => fee ω a s + ind (η ω a s))) ≤
      ∑ b, Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.castQ (Tg.w b) * restAt F Tg Q z hu b)
    (pg : Programs sz) (x1 : ∀ ω a s, X ω a s ≤ 1)
    (Δω : {ω // Us ω} → Deep sz K) (dω : {ω // Us ω} → Tp (Q - 6))
    (tω : {ω // Us ω} → Raw sz Bool) (xω : {ω // Us ω} → K × Coord → Label)
    (G : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ReaderGateP sz K V)
    (hΔ : ∀ ω a s, (G ω a s).Δ = Δω ω) (hk : ∀ ω a s, (G ω a s).sk = key a s)
    (Keep I L : Ω₀ → Fin (2^128) → Fin (2^128) → Prop)
    (P : _root_.Alias29.U2754.DigestP.Point) (y : _root_.Alias29.U2754.Digest.Answer)
    (Active Fits : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Prop)
    (xsA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → List _root_.Alias29.U2754.Digest.Answer)
    (yA : {ω // Us ω} → Fin (2^128) → Fin (2^128) → _root_.Alias29.U2754.Digest.Answer)
    (kind : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → Option LiveKind)
    (paid : {ω // Us ω} → Fin (2^128) → Fin (2^128) → ℕ → ℚ)
    (hX : ∀ (ω : {ω // Us ω}) a s, X ω.1 a s ≤ ind (Keep ω.1 a s))
    (lastWriter : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) (Q - 6) →
      (¬ ∃ j < Q - 6, gridIEP Δω dω tω xω G ω a s j) →
      ∀ i < Q - 6, real pg (key a s) (gridDestP Δω dω tω xω G ω a s)
            (gridServiceP Δω dω ω) (tω ω) i =
          Run (gridServiceP Δω dω ω) (tω ω) (xω ω) i →
        IsSign (gridServiceP Δω dω ω) (tω ω) (xω ω) i → Active ω a s i →
        ¬ Diff pg (key a s) (gridDestP Δω dω tω xω G ω a s) (gridServiceP Δω dω ω) (tω ω) (xω ω)
          (Run (gridServiceP Δω dω ω) (tω ω) (xω ω) i))
    (fits : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) (Q - 6) →
      (¬ ∃ j < Q - 6, gridIEP Δω dω tω xω G ω a s j) →
      ∀ i < Q - 6, IsSign (gridServiceP Δω dω ω) (tω ω) (xω ω) i → Fits ω a s i)
    (hIL : ∀ (ω : {ω // Us ω}) a s, ILaunch pg (key a s) (gridDestP Δω dω tω xω G ω a s)
      (gridServiceP Δω dω ω) (tω ω) (xω ω) (Q - 6) (gridIEP Δω dω tω xω G ω a s) (Active ω a s)
      (Fits ω a s) → I ω.1 a s)
    (so : ∀ (ω : {ω // Us ω}) a s, StepsOff pg (key a s) (gridDestP Δω dω tω xω G ω a s)
      (gridServiceP Δω dω ω) (tω ω) (xω ω) (fun _ => 1) (Keep ω.1 a s) (gridIEP Δω dω tω xω G ω a s)
      (IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) (Q - 6)) False (I ω.1 a s ∨ L ω.1 a s)
      False (η ω.1 a s) P (xsA ω a s) (yA ω a s) (Q - 6))
    (signal : ∀ (ω : {ω // Us ω}) a s, Keep ω.1 a s →
      ¬ IGen (key a s) (gridServiceP Δω dω ω) (tω ω) (xω ω) (Q - 6) →
      (¬ ∃ j < Q - 6, gridIEP Δω dω tω xω G ω a s j) →
      (∀ i ≤ Q - 6, real pg (key a s) (gridDestP Δω dω tω xω G ω a s)
            (gridServiceP Δω dω ω) (tω ω) i =
          Run (gridServiceP Δω dω ω) (tω ω) (xω ω) i) →
      Short2755.Primary.RootGame.Alias29.External.Wide.Scan2754P.event P (xsA ω a s) (yA ω a s) →
      η ω.1 a s)
    (hJeq : ∀ (ω : {ω // Us ω}) a s,
      liveJ (kind ω a s) (Q - 6) = (J (states (xω ω) (gridServiceP Δω dω ω) (tω ω) (Q - 6)) : ℚ))
    (active : ∀ (ω : {ω // Us ω}) a s, ∀ i < Q - 6, ∀ k, kind ω a s i = some k →
      (actionTable2752 k.row).fee ≤ paid ω a s i)
    (idle : ∀ (ω : {ω // Us ω}) a s, ∀ i < Q - 6, kind ω a s i = none → 0 ≤ paid ω a s i)
    (total : ∀ (ω : {ω // Us ω}) a s, (∑ i ∈ range (Q - 6), paid ω a s i) ≤ fee ω.1 a s)
    (fee_off : ∀ ω a s, ¬ Us ω → 0 ≤ fee ω a s)
    (eD : (∑ ω, ∑ a, ∑ s, rowD0 Us (Q - 6) Δω dω tω xω G ω a s) ≤
      ∑ ω, ∑ a, ∑ s, rowH0 Us (Q - 6) kind ω a s)
    (eM : (∑ ω, ∑ a, ∑ s, rowM Us (Q - 6) Δω dω tω xω G ω a s) ≤
      readerGamma * ∑ ω, ∑ a, ∑ s, rowZ Us (Q - 6) kind ω a s)
    (eA : (∑ ω, ∑ a, ∑ s, rowA Us (Q - 6) Δω dω tω xω G ω a s) ≤
      ∑ ω, ∑ a, ∑ s, rowHu Us (Q - 6) kind ω a s)
    {k : ℚ}
    (hI_agg : (∑ ω, ∑ a, ∑ s, ind (I ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) / 2^1500 +
        119808 * Short2755.Windows.floorQ * k)
    (hK_agg : 119808 * k ≤
      (∑ ω, ∑ a, ∑ s, rowStar Us (Q - 6) kind ω a s) +
      119808 * (∑ ω, ∑ a, ∑ s, rowM Us (Q - 6) Δω dω tω xω G ω a s) +
      3115008 * 2^40 * lostMass F Tg * ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)))
    (hL_pop : (∑ ω, ∑ a, ∑ s, ind (L ω a s)) ≤
      ((Fintype.card Ω₀ : ℚ) * (2^128 * 2^128)) *
        (6 * ((Q - 6 : ℕ) : ℚ) * Short2755.Windows.floorQ^2)) :
    GridBounds F Tg Q z hu Us X fee η := by
  have hallow := _root_.Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.PopGate47.ReaderAllowance.inputs Us (rowStar Us (Q - 6) kind)
    (rowM Us (Q - 6) Δω dω tω xω G) count I hI_agg hK_agg
  exact gridBounds_of_place_pop F Tg Q z hu Us X fee η count source pg x1
    Δω dω tω xω G hΔ hk Keep I L P y Active Fits xsA yA
    (rowD0 Us (Q - 6) Δω dω tω xω G) (rowM Us (Q - 6) Δω dω tω xω G)
    (rowA Us (Q - 6) Δω dω tω xω G) (rowH0 Us (Q - 6) kind) (rowZ Us (Q - 6) kind)
    (rowHu Us (Q - 6) kind) (rowKc Us (Q - 6) Δω dω tω xω G kind) (rowStar Us (Q - 6) kind)
    (rowJx Us (Q - 6) Δω dω tω xω)
    hX lastWriter fits hIL so signal
    (rowD0_ge Us (Q - 6) Δω dω tω xω G) (rowM_ge Us (Q - 6) Δω dω tω xω G)
    (rowA_ge Us (Q - 6) Δω dω tω xω G) (rowJx_ge Us (Q - 6) Δω dω tω xω)
    (rowD0_nonneg Us (Q - 6) Δω dω tω xω G) (rowM_nonneg Us (Q - 6) Δω dω tω xω G)
    (rowA_nonneg Us (Q - 6) Δω dω tω xω G) (rowZ_nonneg Us (Q - 6) kind)
    (rowJx_nonneg Us (Q - 6) Δω dω tω xω)
    eD eM eA
    (rowBudget Us (Q - 6) Δω dω tω xω G kind fee paid hJeq active idle total fee_off)
    hallow.1 hallow.2 hL_pop

#print axioms hitsOn_spec
#print axioms hitsOn_eq_sum_fin
#print axioms onUsable_spec
#print axioms onUsable_neg
#print axioms budget_of_paid
#print axioms liveZ_nonneg
#print axioms rowD0_nonneg
#print axioms rowM_nonneg
#print axioms rowA_nonneg
#print axioms rowZ_nonneg
#print axioms rowJx_nonneg
#print axioms rowD0_ge
#print axioms rowM_ge
#print axioms rowA_ge
#print axioms rowJx_ge
#print axioms rowBudget
#print axioms gridBounds_of_rowCharges

end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed
