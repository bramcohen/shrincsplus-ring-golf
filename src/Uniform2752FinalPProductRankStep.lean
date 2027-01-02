import Uniform2752FinalPProductEventsV2
import Uniform2754ChainActiveRole
import Uniform2754SmallGrid
import Uniform2754ChainBinsWeights

/-!
Statement and proofs; built by the lead before landing.

Statement first. The one-block rank-group step premise of the Product chain, as a named
proposition, and the row functional it is stated with:
* `RankStep.rowV2 b m r vShift rn z V`: the one-block conditional row payment of
  `docs/reduction/Uniform2754WorkerThreeRankStep.md` §1 (`(F/N) V 0` off retention; otherwise the
  tent bins `bin N F j / (2048 N)` against `V (cl r (j + e - m + v))`, with the two `sigma0`
  shifts at block `0`);
* `RankStep.RoleModeMatch A W L outR sw sh`: the three role rows of §1 (role 0: `sw = sh = false`;
  role 1: `sw = true`, `sh = false`, `|W| = 1`, `A` and `L` arbitrary; role 2: `sw = false`,
  `sh = true`, `|L| = 1`);
* `RankStepHolds eBank`: for every finite roster, history assignment, role row, `d : Fin 4`,
  lane `r ≤ 48`, shift `vShift` and antitone nonnegative exit pages `V_exit`, the `Pick`-weighted
  average of `rowV2` is at most the `eBank` `laneMix` sum over `2 ^ 60` (§1, display (1));
* `RankStep.quietAverageV2`: the word average of `rowV2` over all labels equals the average over
  the roster when every other label is dark (used by the step reduction).
`RankStepHolds sharedEBank` is NOT proved here: it is the named input of the consumers.
The paper proof is `docs/reduction/Uniform2754WorkerThreeRankStep.md`.
Namespace `Uniform2754.ChainDetailed.Product.RankStep` (and `RankStepHolds` in
`Uniform2754.ChainDetailed.Product`).
Status of pieces: definitions and `quietAverageV2` are status (a); `RankStepHolds` is a definition
(a proposition), proved nowhere in Lean.
-/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

namespace Uniform2754.ChainDetailed.Product

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open scoped Classical BigOperators

namespace RankStep

private theorem mem_filter_iff {α : Type} {P : α → Prop} {instDec : DecidablePred P}
    {s : Finset α} {x : α} :
    x ∈ @Finset.filter α P instDec s ↔ x ∈ s ∧ P x :=
  @Finset.mem_filter α P instDec s x

private theorem card_filter_eq_sum_ite {α : Type} {P : α → Prop} {instDec : DecidablePred P}
    {s : Finset α} :
    (@Finset.filter α P instDec s).card = ∑ x ∈ s, @ite _ (P x) (instDec x) 1 0 :=
  @Finset.card_filter α P instDec s

/-- The number of labels whose run sends at this block. -/
def wideCount {J : Type} [Fintype J] (rn : J → Reentry.Run) : ℕ :=
  (Finset.univ.filter fun x : J => (rn x).wide = true).card

/-- The three role rows of `Uniform2754WorkerThreeRankStep.md` §1. -/
def RoleModeMatch {H : Type} (_A W L : Finset H) (outR : ℕ) (sw sh_bool : Bool) : Prop :=
  (outR = 0 ∧ sw = false ∧ sh_bool = false) ∨
  (outR = 1 ∧ sw = true ∧ sh_bool = false ∧ W.card = 1) ∨
  (outR = 2 ∧ sw = false ∧ sh_bool = true ∧ L.card = 1)

/-- The narrower role-1 row (`A = ∅`, `|W| = 1`, `L = ∅`) implies the row of §1. -/
theorem roleModeMatch_of_narrow {H : Type} {A W L : Finset H} {outR : ℕ} {sw sh_bool : Bool}
    (h : (outR = 0 ∧ sw = false ∧ sh_bool = false) ∨
      (outR = 1 ∧ sw = true ∧ sh_bool = false ∧ A = ∅ ∧ W.card = 1 ∧ L = ∅) ∨
      (outR = 2 ∧ sw = false ∧ sh_bool = true ∧ L.card = 1)) :
    RoleModeMatch A W L outR sw sh_bool := by
  rcases h with h | ⟨h1, h2, h3, _, h5, _⟩ | h
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, h2, h3, h5⟩)
  · exact Or.inr (Or.inr h)

noncomputable def rowV2 (b m r vShift : ℕ) {J : Type} [Fintype J]
    (rn : J → Reentry.Run) (z : J → Fin (Paths.radix b)) (V : ℕ → ℚ) : ℚ :=
  let N := Paths.radix b
  let F := Reentry.Frame.outcome b rn z
  if ¬ Reentry.ChainBins.retained rn then
    ((F : ℚ) / (N : ℚ)) * V 0
  else if b = 0 then
    let i := (Finset.univ.filter fun j : J => ((rn j).atSlot 3).live = true).card
    ∑ jb ∈ Finset.range 12,
      ((Short2755.Primary.RootGame.Alias29.bin N F jb : ℚ) / ((N : ℚ) * 2048)) *
        (sigmaLoWt i * V (cl r ((jb : ℤ) + sigmaShift i)) +
         sigmaHiWt i * V (cl r ((jb : ℤ) + (sigmaShift i + 1))))
  else
    let e := wideCount rn
    ∑ jb ∈ Finset.range 12,
      ((Short2755.Primary.RootGame.Alias29.bin N F jb : ℚ) / ((N : ℚ) * 2048)) *
        V (cl r ((jb : ℤ) + (e : ℤ) - (m : ℤ) + (vShift : ℤ)))

theorem rowV2_nonneg (b m r vShift : ℕ) {J : Type} [Fintype J]
    (rn : J → Reentry.Run) (z : J → Fin (Paths.radix b)) (V : ℕ → ℚ)
    (hcard8 : b = 0 → (Finset.univ.filter fun j : J => ((rn j).atSlot 3).live = true).card ≤ 8)
    (hV : ∀ r' ≤ 48, 0 ≤ V r') :
    0 ≤ rowV2 b m r vShift rn z V := by
  unfold rowV2
  by_cases hret : ¬ Reentry.ChainBins.retained rn
  · rw [if_pos hret]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (hV 0 (Nat.zero_le 48))
  · rw [if_neg hret]
    have hret' : Reentry.ChainBins.retained rn := Classical.not_not.mp hret
    by_cases hb0 : b = 0
    · rw [if_pos hb0]
      let i := (Finset.univ.filter fun j : J => ((rn j).atSlot 3).live = true).card
      have hi1 : 1 ≤ i := by
        obtain ⟨j₀, hj₀⟩ := hret'.2.2
        exact Finset.card_pos.mpr ⟨j₀, mem_filter_iff.mpr ⟨Finset.mem_univ j₀, hj₀⟩⟩
      have hi8 : i ≤ 8 := hcard8 hb0
      obtain ⟨hlo_nn, hhi_nn, _, _, _⟩ :=
        fee_sigma0_split hi1 hi8 (θ := 0) (z := 0) le_rfl le_rfl
      refine Finset.sum_nonneg fun jb _ => ?_
      refine mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) ?_
      exact add_nonneg
        (mul_nonneg hlo_nn (hV _ (cl_le r _)))
        (mul_nonneg hhi_nn (hV _ (cl_le r _)))
    · rw [if_neg hb0]
      refine Finset.sum_nonneg fun jb _ => ?_
      exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) (by positivity)) (hV _ (cl_le r _))

theorem quietRowV2 {H : Type} [Fintype H] [DecidableEq H]
    (b m r vShift : ℕ) (P : Finset H) (rn : H → Reentry.Run)
    (z : H → Fin (Paths.radix b)) (V : ℕ → ℚ)
    (off : ∀ j, j ∉ P → rn j = .dark) :
    rowV2 b m r vShift rn z V =
      rowV2 b m r vShift (fun j : ↥P => rn j.val) (fun j : ↥P => z j.val) V := by
  have hex : ∀ (f : Reentry.Run → Prop), ¬ f .dark →
      ((∃ j, f (rn j)) ↔ (∃ j : ↥P, f (rn j.val))) := by
    intro f hnd
    refine ⟨?_, fun ⟨j, hj⟩ => ⟨j.val, hj⟩⟩
    rintro ⟨j, hj⟩
    by_cases hm : j ∈ P
    · exact ⟨⟨j, hm⟩, hj⟩
    · rw [off j hm] at hj; exact (hnd hj).elim
  have hcard_pred : ∀ (f : Reentry.Run → Bool), f .dark = false →
      (Finset.univ.filter fun j : H => f (rn j) = true).card =
        (Finset.univ.filter fun j : ↥P => f (rn j.val) = true).card := by
    intro f hfd
    simp only [card_filter_eq_sum_ite]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun j : H => j ∈ P)]
    have h0 : (∑ j : {j : H // j ∉ P}, if f (rn j.val) = true then (1 : ℕ) else 0) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [off j.val j.property, hfd]; simp
    rw [h0, Nat.add_zero]
    exact Finset.sum_congr (by ext; simp) fun _ _ => rfl
  have hoc : ∀ d, Reentry.ChainBins.occupied rn d ↔
      Reentry.ChainBins.occupied (fun j : ↥P => rn j.val) d :=
    fun d => hex (fun x => (x.atSlot d).central = true) (by simp [Reentry.Run.atSlot]; decide)
  have hre : Reentry.ChainBins.retained rn ↔
      Reentry.ChainBins.retained (fun j : ↥P => rn j.val) := by
    simp only [Reentry.ChainBins.retained, hoc,
      hex (fun x => (x.atSlot 3).live = true) (by decide)]
  have hou : Reentry.Frame.outcome b rn z =
      Reentry.Frame.outcome b (fun j : ↥P => rn j.val) (fun j : ↥P => z j.val) := by
    unfold Reentry.Frame.outcome
    apply congrArg
    refine le_antisymm ?_ ?_
    · rw [_root_.Alias29.Transform.Dep.max_le]
      intro j
      by_cases hj : j ∈ P
      · exact (_root_.Alias29.Transform.Dep.max_le
          (fun x : ↥P => Paths.offerAt b ((rn x.val).atom 2))
          (fun x : ↥P => z x.val) _).mp le_rfl ⟨j, hj⟩
      · have heq0 : Paths.offerAt b ((rn j).atom 2) (z j) = 0 := by
          funext i
          simp [off j hj, Reentry.Run.atom, Paths.offerAt, Paths.select,
            show 4 ≠ i.val by have := i.isLt; omega]
        rw [heq0]
        exact fun _ => Nat.zero_le _
    · rw [_root_.Alias29.Transform.Dep.max_le]
      intro j
      exact (_root_.Alias29.Transform.Dep.max_le
        (fun x : H => Paths.offerAt b ((rn x).atom 2)) z _).mp le_rfl j.val
  have hlive_c := hcard_pred (fun x => (x.atSlot 3).live) rfl
  have hwide_c := hcard_pred Reentry.Run.wide rfl
  unfold rowV2 wideCount
  simp only [hre, hou, hlive_c, hwide_c]

theorem quietAverageV2 {H : Type} [Fintype H] [DecidableEq H]
    (b m r vShift : ℕ) (P : Finset H) (rn : H → Reentry.Run) (V : ℕ → ℚ)
    (off : ∀ j, j ∉ P → rn j = .dark) :
    (∑ z : H → Fin (Paths.radix b), rowV2 b m r vShift rn z V) /
      (Paths.radix b : ℚ) ^ Fintype.card H =
    (∑ z : ↥P → Fin (Paths.radix b),
      rowV2 b m r vShift (fun j : ↥P => rn j.val) z V) /
      (Paths.radix b : ℚ) ^ P.card := by
  let N_compl := {j : H // j ∉ P}
  let E := Equiv.piEquivPiSubtypeProd (fun j : H => j ∈ P) (fun _ => Fin (Paths.radix b))
  have hforget : ∀ (F : (↥P → Fin (Paths.radix b)) → ℚ),
      (∑ z : H → Fin (Paths.radix b), F (fun j => z j.val)) =
        (Paths.radix b : ℚ) ^ Fintype.card N_compl * ∑ y, F y := by
    intro F
    rw [← E.symm.sum_comp (fun z => F (fun j => z j.val)),
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have he : ∀ x : N_compl → Fin (Paths.radix b),
        (fun j : ↥P => E.symm (y, x) j.val) = y :=
      fun x => congrArg Prod.fst (E.apply_symm_apply (y, x))
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    congr 2
  have hcard : Fintype.card H = Fintype.card N_compl + P.card := by
    rw [add_comm, ← Fintype.card_coe, ← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun j : H => j ∈ P)).symm
  simp_rw [quietRowV2 b m r vShift P rn _ V off]
  rw [hforget (fun z => rowV2 b m r vShift (fun j : ↥P => rn j.val) z V),
    hcard, pow_add]
  apply mul_div_mul_left
  have hpos := (Paths.limits b).1
  positivity

end RankStep

open RankStep in
/-- The one-block rank-group step premise (`Uniform2754WorkerThreeRankStep.md` §1, display (1)):
the `Pick`-weighted average of `rowV2` on a roster of `k' + m ≤ 8` labels (`m ≤ 4` entrants) is at
most the `eBank` `laneMix` sum of its group over `2 ^ 60`. -/
def RankStepHolds (eBank : CellCommon.EdgeBank) : Prop :=
  ∀ {H : Type} [Fintype H] [DecidableEq H]
    {u b : ℕ} (_hu : u = 16 ∨ u = 32) (_hb : b < 11)
    (s : H → Reentry.Paired.ChainHistory.Kind)
    {A W L : Finset H}
    (_hA : A ⊆ Reentry.ChainBins.Group.pool s .free)
    (_hW : W ⊆ Reentry.ChainBins.Group.pool s .older)
    (_hL : L ⊆ Reentry.ChainBins.Group.pool s .fresh)
    {outR : ℕ} {sw sh_bool : Bool}
    (_hmode : RoleModeMatch A W L outR sw sh_bool)
    (_hkm : Reentry.Paired.ChainHistory.population s .center + (A.card + W.card + L.card) ≤ 8)
    (_hm4 : A.card + W.card + L.card ≤ 4)
    {vShift : ℕ} (_hb0 : b = 0 → A.card + W.card + L.card = 0 ∧ vShift = 0)
    (_hrole : if shapeOf u b < 4 ∨ A.card + W.card + L.card = 0 then outR = 0 else outR < 3)
    (d : Fin 4) {r : ℕ} (_hr : r ≤ 48)
    (V_exit : ℕ → ℕ → ℕ → ℚ)
    (_hV_nn : ∀ ea eb r', r' ≤ 48 → 0 ≤ V_exit ea eb r')
    (_hV_anti : ∀ ea eb r', r' < 48 → V_exit ea eb (r' + 1) ≤ V_exit ea eb r'),
    let P := Reentry.ChainBins.Group.roster s A W L
    let k' := Reentry.Paired.ChainHistory.population s .center
    let m := A.card + W.card + L.card
    (∑ p : Reentry.ChainBins.Group.Pick u b s P,
      (∏ j : ↥P, Reentry.ChainBins.Group.localCost sw sh_bool d (s j.val)
        (Reentry.ChainBins.Group.emit p j)) *
      ((∑ z : ↥P → Fin (Paths.radix b),
        rowV2 b m r vShift (Uniform2754.ChainActive.runs p) z
          (V_exit (Uniform2754.ChainActive.counts p .two)
            (Uniform2754.ChainActive.counts p .one))) /
        (Paths.radix b : ℚ) ^ P.card)) ≤
    (((eBank.get (groupIdx (shapeOf u b) outR k' m)).map fun e =>
      laneMix (fun _ _ r' => V_exit e.a e.b r') 0 ⟨0, 0, 0, 0, 0⟩ r vShift
        (edgeVec e)).sum) / (2 : ℚ) ^ 60

end Uniform2754.ChainDetailed.Product
