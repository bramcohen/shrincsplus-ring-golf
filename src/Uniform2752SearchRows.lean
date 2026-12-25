import Uniform2752Search
import Uniform2752BridgeStrict
import Uniform2752BridgeWide

/-! Match the four-layer census and draw model with the two 2,752 stage rows.
The selected words have the extra zero-start screen. The covering words
are a proper superset, with a smaller miss probability at the same carry. -/

namespace Uniform2752.CountScreen
open Uniform2753.CountScreen (missFraction missFraction_eq)
open Uniform2753.CountScreen.Rates
open Uniform2752.Bridge (strict wide)
open Finset

/-- Reconstruct the six stage inputs from either count. The ceilings
depend on the chosen set of accepted words. -/
def asBridge (accept : Data → ℕ) : Bridge.Data where
  NX := newNX
  NS := fun i => accept (data i)
  CT := newCT
  Q := fun i => ⌈10^7 * reject (newNX i) (accept (data i))⌉₊
  SR := fun i =>
    let p := chance (accept (data i))
    ⌈10^10 * z * p / denominator p⌉₊
  O := fun i => (data i).offers

theorem strict_eq : strict = asBridge Data.screened := by
  simp only [Bridge.strict, asBridge, Bridge.Data.mk.injEq]
  repeat' apply And.intro
  all_goals funext i; rcases i with _ | _ | _ | i <;> try rfl
  all_goals simp only [newNX, data]; decide +kernel

theorem wide_eq : wide = asBridge Data.ns := by
  simp only [Bridge.wide, asBridge, Bridge.Data.mk.injEq]
  repeat' apply And.intro
  all_goals funext i; rcases i with _ | _ | _ | i <;> try rfl
  all_goals simp only [newNX, data]; decide +kernel

theorem strict_multiplier : ∀ i < 4, strict.SR i = (data i).multiplier := by
  decide +kernel

theorem accepted_counts {i : ℕ} (hi : i < 4) :
    (layer i).selected.card = strict.NS i ∧ (layer i).admissible.card = wide.NS i := by
  rw [strict_eq, wide_eq]
  exact ⟨(counts hi).2.2, (counts hi).2.1⟩

theorem selected_ssubset {i : ℕ} (hi : i < 4) :
    (layer i).selected ⊂ (layer i).admissible := by
  constructor
  · intro d hd
    obtain ⟨v,c,_⟩ := ((layer i).mem_selected d).mp hd
    exact ((layer i).mem_admissible d).mpr ⟨v,c⟩
  · intro h
    have smaller : ∀ l < 4, strict.NS l < wide.NS l := by decide +kernel
    have le := card_le_card h
    rw [(accepted_counts hi).1, (accepted_counts hi).2] at le
    exact (smaller i hi).not_ge le

/-- The exact left-hand side of `Bridge.stage`, before casting to ℝ. -/
def stageCost (d : Bridge.Data) (i : ℕ) : ℚ :=
  Bridge.loss i + (1 - Bridge.chance d i) ^ d.O i + Bridge.reject d i ^ 14

/-- The full decoder expression equals the strict stage cost, for every
allowed carry. Neither side uses a rounded power. -/
theorem search_eq_stage {i c : ℕ} (hi : i < 4) (hc : c < newCT i) :
    let ok := selectedDraws (layer i) (newCT i) c
    loss i + missFraction (range (2^144)) ok (data i).offers +
      missFraction (allDraws (layer i) (newCT i) c) ok 14 = stageCost strict i := by
  obtain ⟨p, q⟩ := draw_rates hc (checked i hi) (checks i hi)
  have agree : ∀ l < 4, loss l = Bridge.loss l ∧
      Bridge.chance strict l = chance (data l).screened ∧
      Bridge.reject strict l = reject (data l).nx (data l).screened ∧
      strict.O l = (data l).offers := by decide +kernel
  obtain ⟨same, left, right, offers_eq⟩ := agree i hi
  dsimp only [newCT]
  rw [missFraction_eq, missFraction_eq, p, q, same, stageCost, left, right, offers_eq]

/-- `search_bound` supplies the exact stage with the smaller census budget. -/
theorem strict_bound {i : ℕ} (hi : i < 4) :
    stageCost strict i ≤ ((data i).share / 10000 : ℚ) / 2 ^ bits i := by
  have hc : 0 < newCT i := (checks i hi).2.2.2.1
  exact (search_eq_stage hi hc).symm.trans_le (search_bound hi hc)

theorem wide_lt_strict {i : ℕ} (hi : i < 4) :
    stageCost wide i < stageCost strict i := by
  have rows : ∀ l < 4, Bridge.chance wide l ≤ 1 ∧
      Bridge.chance strict l < Bridge.chance wide l ∧
      Bridge.reject wide l ^ 14 < Bridge.reject strict l ^ 14 ∧
      wide.O l = strict.O l := by decide +kernel
  obtain ⟨h, p, q, e⟩ := rows i hi
  unfold stageCost
  rw [e]
  exact add_lt_add_of_le_of_lt
    (add_le_add le_rfl (pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub_left p.le _) _)) q

theorem budgets : ∀ i < 4, ((data i).share / 10000 : ℚ) / 2 ^ bits i <
    1 / 2 ^ Alt131.B i ∧ 1 / 2 ^ Alt131.B i < Bridge.rate wide i ∧
    Bridge.rate wide i < Bridge.rate strict i ∧ Bridge.rate strict i < Alt131.pL i := by
  decide +kernel

/-- In particular the decoder bound implies the strict stage theorem
with slack, without using either numerical bridge certificate. -/
theorem stage_of_search {i : ℕ} (hi : i < 4) :
    (Bridge.loss i : ℝ) + (1 - (Bridge.chance strict i : ℝ)) ^ strict.O i +
      (Bridge.reject strict i : ℝ) ^ 14 < (Alt131.pL i : ℝ) := by
  obtain ⟨h, a, b, c⟩ := budgets i hi
  have e := (Rat.cast_lt (K := ℝ)).mpr ((strict_bound hi).trans_lt (h.trans (a.trans (b.trans c))))
  unfold stageCost at e
  push_cast at e
  exact e

#print axioms strict_eq
#print axioms wide_eq
#print axioms strict_multiplier
#print axioms accepted_counts
#print axioms selected_ssubset
#print axioms search_eq_stage
#print axioms strict_bound
#print axioms wide_lt_strict
#print axioms budgets
#print axioms stage_of_search
end Uniform2752.CountScreen
