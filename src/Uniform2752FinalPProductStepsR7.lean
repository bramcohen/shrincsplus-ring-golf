import Uniform2752FinalPProductStepsR6
import Uniform2752FinalPProductStepsR7N
/-!
Statement and proofs; built by the lead before landing.

Part 7 of 8 of the StepsR chain: a port of `Uniform2752FinalPProductStepsV2` (carbon-a1, never
built) with the one-block rank step taken as the NAMED INPUT `[Fact (RankStepHolds sharedEBank)]`
(`Uniform2752FinalPProductRankStep`) in place of `RanksV2.rankGroup_step_le`, from
`retained_sector_step_le` (part 6) on. Namespace `Uniform2754.ChainDetailed.Product.StepsR`.
-/
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

namespace Uniform2754.ChainDetailed.Product

open Finset
open Uniform2754.ChainCompact
open Short2755.Primary.RootGame
open Short2755.Primary.RateAudit
open Short2755.Primary.RootGame.Alias29
open Uniform2754.ChainDetailed.Product.CellCommon
open Uniform2754.ChainDetailed.Product.SharedEBank
open Uniform2754.ChainDetailed.Product.RankStep
open scoped Classical BigOperators NNRat
noncomputable section

namespace StepsR

variable [Fact (RankStepHolds sharedEBank)]

theorem mix_foldl_val_gen (m role older w1 d1 s1 e1 : ℕ)
    (mix : List (ℕ × ℕ × ℕ)) (a3 : List ExactRawTerm)
    (cv : ℕ → ℕ → ℕ → ℕ → ℚ) (hd1 : d1 ≠ 0) (he1 : e1 ≠ 0)
    (hmx_den : ∀ mx ∈ mix, mx.2.2 ≠ 0) :
    ((mix.foldl (fun acc mx =>
      if mx.2.1 = 0 then acc else
      let wtNum := (w1 * s1 * mx.2.1) <<< 20
      let wtDen := d1 * e1 * mx.2.2
      (m, role, older, mx.1, wtNum, wtDen) :: acc) a3).map
        (fun tm => ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) *
          cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1)).sum =
    (a3.map (fun tm => ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) *
        cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1)).sum +
      (((w1 : ℚ) * (2 : ℚ) ^ 20) / (d1 : ℚ)) *
        (((s1 : ℚ) / (e1 : ℚ)) *
          (mix.map (fun mx => ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) * cv m role older mx.1)).sum) := by
  haveI := rankStepHoldsNarrow_of_wide
  exact Narrow.mix_foldl_val_gen m role older w1 d1 s1 e1 mix a3 cv hd1 he1 hmx_den

theorem chord_foldl_val_gen (m role w1 d1 : ℕ)
    (chord mix : List (ℕ × ℕ × ℕ)) (a2 : List ExactRawTerm)
    (cv : ℕ → ℕ → ℕ → ℕ → ℚ) (hd1 : d1 ≠ 0)
    (hch_den : ∀ ch ∈ chord, ch.2.2 ≠ 0) (hmx_den : ∀ mx ∈ mix, mx.2.2 ≠ 0) :
    ((chord.foldl (fun acc ch =>
      if ch.2.1 = 0 then acc else
      mix.foldl (fun a3 mx =>
        if mx.2.1 = 0 then a3 else
        let wtNum := (w1 * ch.2.1 * mx.2.1) <<< 20
        let wtDen := d1 * ch.2.2 * mx.2.2
        (m, role, ch.1, mx.1, wtNum, wtDen) :: a3) acc) a2).map
        (fun tm => ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) *
          cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1)).sum =
    (a2.map (fun tm => ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) *
        cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1)).sum +
      (((w1 : ℚ) * (2 : ℚ) ^ 20) / (d1 : ℚ)) *
        (chord.map (fun ch =>
          ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) *
            (mix.map (fun mx => ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) * cv m role ch.1 mx.1)).sum)).sum := by
  haveI := rankStepHoldsNarrow_of_wide
  exact Narrow.chord_foldl_val_gen m role w1 d1 chord mix a2 cv hd1 hch_den hmx_den

theorem raw_foldl_val_gen (m : ℕ)
    (raw chord mix : List (ℕ × ℕ × ℕ)) (a1 : List ExactRawTerm)
    (cv : ℕ → ℕ → ℕ → ℕ → ℚ)
    (hrw_den : ∀ rw0 ∈ raw, rw0.2.2 ≠ 0)
    (hch_den : ∀ ch ∈ chord, ch.2.2 ≠ 0)
    (hmx_den : ∀ mx ∈ mix, mx.2.2 ≠ 0) :
    ((raw.foldl (fun acc rw0 =>
      if rw0.2.1 = 0 then acc else
      chord.foldl (fun a2 ch =>
        if ch.2.1 = 0 then a2 else
        mix.foldl (fun a3 mx =>
          if mx.2.1 = 0 then a3 else
          let wtNum := (rw0.2.1 * ch.2.1 * mx.2.1) <<< 20
          let wtDen := rw0.2.2 * ch.2.2 * mx.2.2
          (m, rw0.1, ch.1, mx.1, wtNum, wtDen) :: a3) a2) acc) a1).map
        (fun tm => ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) *
          cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1)).sum =
    (a1.map (fun tm => ((tm.2.2.2.2.1 : ℚ) / (tm.2.2.2.2.2 : ℚ)) *
        cv tm.1 tm.2.1 tm.2.2.1 tm.2.2.2.1)).sum +
      (raw.map (fun rw0 =>
        (((rw0.2.1 : ℚ) * (2 : ℚ) ^ 20) / (rw0.2.2 : ℚ)) *
          (chord.map (fun ch =>
            ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) *
              (mix.map (fun mx =>
                ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) * cv m rw0.1 ch.1 mx.1)).sum)).sum)).sum := by
  haveI := rankStepHoldsNarrow_of_wide
  exact Narrow.raw_foldl_val_gen m raw chord mix a1 cv hrw_den hch_den hmx_den

theorem sum_items_reverse_gen {α : Type} (xs : List α) (g : α → ℚ) :
    (xs.reverse.map g).sum = (xs.map g).sum := by
  haveI := rankStepHoldsNarrow_of_wide
  exact Narrow.sum_items_reverse_gen xs g

theorem lsum_div {β : Type} (M : List β) (f : β → ℚ) (D : ℚ) :
    (M.map fun x => f x / D).sum = (M.map f).sum / D := by
  haveI := rankStepHoldsNarrow_of_wide
  exact Narrow.lsum_div M f D

theorem grouped_sectors_le_scaledCst {k : Fin 3} (hk : k.val = 0 ∨ k.val = 1)
    {q : ℕ} {rad : ℕ → ℕ → ℕ → ℕ} {quota : ℕ → List (ℕ × ℕ × ℕ)}
    (hquota : checkQuotaTable (Event.width k) q quota = true)
    {j : ℕ} (hj : j < 11)
    (s_kind : Fin q → Reentry.Paired.ChainHistory.Kind)
    (hj0_w0 : j = 0 → (ChainDetailed.state s_kind).w = 0)
    {r_j : ℕ} (hr_j : r_j ≤ 48) :
    let u := Event.width k
    let Oe := exactOffersOf q u rad quota sharedEBank
    let st := ChainDetailed.state s_kind
    let n := q - st.k - st.x - st.y - st.h
    let n_free := (Reentry.ChainBins.Group.pool s_kind .free).card
    let p_j1 := 40 + 12 * (11 - (j + 1))
    let secBound (a_c w_c l : ℕ) : ℚ :=
      let t := a_c + w_c
      let m := t + l
      let rem := st.h - l
      if st.k + m > 8 ∨ m > 4 ∨ q - n + t > 9 then
        Reentry.ChainBins.Group.scalar u j a_c w_c l *
          Reentry.ChainBins.Spill.uplift a_c w_c l *
          ((rad j st.k m : ℚ) / (2 : ℚ) ^ 244) *
          Reentry.ChainBins.Spill.afterFee (111 / 100) s_kind l *
          rho ^ n
      else
        let outR : ℕ :=
          if Reentry.ChainBins.Group.spikeW a_c w_c l then 1
          else if l = 1 then 2 else 0
        let maxW := min q 9 - st.k - st.x - st.y - m
        let chord : List (ℕ × ℕ × ℕ) :=
          if 3 ≤ j ∧ j ≤ 9 ∧ 0 < rem ∧ rem < maxW then
            [(0, maxW - rem, maxW), (maxW, rem, maxW)]
          else [(rem, 1, 1)]
        let mix : List (ℕ × ℕ × ℕ) :=
          if j = 3 then quota (min q (q - n + st.w + t)) else [(0, 1, 1)]
        Reentry.ChainBins.Group.scalar u j a_c w_c l * rho ^ m *
          ((chord.map fun ch =>
            ((ch.2.1 : ℚ) / (ch.2.2 : ℚ)) *
              ((mix.map fun mx =>
                ((mx.2.1 : ℚ) / (mx.2.2 : ℚ)) *
                  ((((sharedEBank.get (groupIdx (shapeOf u j) outR st.k m)).map fun e =>
                    laneMix (CstPhysV2 k q Oe) (j + 1)
                      (nextStateKXY st.k st.x st.y m ch.1 e) r_j mx.1
                      (edgeVec e)).sum) /
                    ((2 : ℚ) ^ 60 * (2 : ℚ) ^ p_j1))).sum)).sum)
    Reentry.ChainBins.Group.grouped n_free st.w st.h secBound ≤
      scaledCst k q Oe j st r_j := by
  haveI := rankStepHoldsNarrow_of_wide
  exact Narrow.grouped_sectors_le_scaledCst hk hquota hj s_kind hj0_w0 hr_j

#print axioms mix_foldl_val_gen
#print axioms chord_foldl_val_gen
#print axioms raw_foldl_val_gen
#print axioms sum_items_reverse_gen
#print axioms lsum_div
#print axioms grouped_sectors_le_scaledCst

end StepsR
end
end Uniform2754.ChainDetailed.Product
