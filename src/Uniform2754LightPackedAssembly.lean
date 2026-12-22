import Uniform2754LightPackedRoute
import Uniform2754ChainPhysicalInvoiceSplit

/-! UNTESTED. End-to-end skeleton for the low-load physical bound.

`Physical.packed_route_physicalLow` concludes `smallBill deepRate ≤ p.total / 10^6`, the conclusion of
`Physical.physicalLow`, from the five fields of `Physical.Inputs` taken as hypotheses named after the fields.
The field `retained` is not a hypothesis: it is discharged by the packed route, from a `PackedPlan`
(the grid invoice, thresholds, packed depth and bases, and the room inequality of `packed_route_retained`).

Map of the open obligations (field: where it is proved, if anywhere). Entries marked candidate are unchecked.
  three       totalCost tripleRows <= p.three         exact identity only: LightTriplePrice (Physical.tripleRows_actual,
              tripleRows_rebate). Reduced to cells: Physical.three_of_cells (u : CellUnits) concludes
              totalCost tripleRows <= (Prices.targets exactRows).three (= batchedTargets.three) from
              cells : forall i j k, inRange j -> 4 <= i+1 -> 4 < k+j -> 10^6 * commonPrice k i *
              occurrenceCost (shape j 3) k (i+1) <= (u i j k : Q)/10^12 and room : unitTotal u <= 1870230649 * 10^6.
  deep        largeBill (during deepRate) <= batchedDeep/10^6 = 1012.982/10^6. No owner result reaches this on main.
              Closest on main (premises gap/complete/late/enough over Forest, Active, sharedInvoice, EndpointQuote):
              ChainRepairGapTrimQuote.trimQuote <= 1798.64/10^6, ChainRepairGapPoolLedger.sharedQuote and
              ChainRepairGapClipQuoted.restoredQuote <= 1968.10/10^6, and the general program bounds
              ChainRepairPhysicalPool/Bill (<= program G p last/10^6, ChainRepairGapLoadBudget with 1582594199 ticks).
              The target is a budget share (62378397285/10^7 minus batchedUpper minus 1012.982 leaves batchedReserve),
              not a proved quote, so deep needs a high-load owner result about 786/10^6 below trimQuote. Open.
              three at the use site (with the w2-three and w4-kh overlays): apply Project.byBooks (books C, per-load
              excess bound) to supply the three hypothesis; no wrapper module imports it. Likewise the fitted bases:
              pass Sources.BaseMenus.base (w6-base-menus overlay) as the base argument of PackedPlan.ofRows. Closed
              assembly over the owners:
              LightPackedOwners packed_route_from_owners (three, later, bills, check, direct, projection, inc, plan,
              deep); complete without its own premise: LightPackedComplete packed_route_batchedFit_from_five.
              Owner route (W2, per primary): Project.bySchedule concludes
              totalCost tripleRows <= (Prices.targets exactRows).three directly; it is not yet on main or on this
              branch, so this hypothesis is taken from there when it lands.
  complete    totalCost otherRows <= p.complete       exact identity only: LightCompletePrice (completeRows_actual);
              Reduced to cells: Physical.complete_of_cells (u v : CellUnits) from shortPay (minor rows, 5 <= i+1,
              8 < k+j+(i+1)) and longPay (long rows, 10 <= i+1) of the same cell form and
              room : unitTotal u + unitTotal v <= 376549258 * 10^6. The cell certificates are still open.
              Direct route on main (public main 4251bce8): Physical.CompleteInvoice.complete
              (h : forall i, exists ticks, Paid i ticks) : totalCost otherRows <= (Prices.targets exactRows).complete
              (Uniform2754CompleteInvoice; also CompleteOrdered, CompleteSizes). Remaining premise: the Paid obligations.
              Wrappers: LightCompleteFour (paid_four: load four costs zero ticks), LightCompletePool
              (complete_pooled, 949 unused load-four ticks shared), LightCompleteOrdered (pooled price reduced to
              upper bounds on ordered and alias fees, linking CompleteOrdered.residualBound). Certificates for loads
              5..28 belong to the W4 worker (CompletePolicy, GridSteps).
  incomplete  totalCost gapRows <= p.gap              LightIncompletePrice gives the exact identity and Physical.gap_of_active_cells (pay on cells with
              inRange j, 4 <= i+1 and Major.threshold k j <= i+1 against D1.cells i j k / 10^8); candidate, conditional: Physical.Assembly.Stem.D1.paidBills
              (IncompleteD1PaidBill) gives totalCost gapRows <= 50813/100 = batchedTargets.gap (508.13), the real final
              target, not the 482 of Prices.targets. Deeper route on main (reported by the peer, unchecked): IncompleteD1Invoice.invoice
              supplies Bills by choosing schedules, then IncompleteD1CellCheck.checkedInvoice needs only
              (book : hasPrices) and (input : forall i j k, inRange j -> 4 <= i.val+1 -> (i,j,k) notin emptyCases ->
              Nonempty (CellCheck book i j k)).
              Active-cell form: LightActiveBills Physical.Assembly.Stem.D1.paid_active, the same Bills and weighted
              comparison with the extra antecedent Major.threshold k j <= i+1 (no D1 estimate below the threshold).
              Direct premises of paidBills: (p : Bills) and
              check : forall i j k, inRange j -> 4 <= i.val+1 -> weighted p i j k <= (D1.cells i j k : Q)/10^8.
  late        Edge.late * 10^6 <= p.late              candidate, conditional: Physical.Late.Rows.weightedLate
              (ChainLateProofDpWeightedClose) gives Edge.late * 10^6 <= batchedTargets.late, so it needs
              batchedTargets.late <= p.late. Remaining premises:
                d   : pooled direct <= 723609753     (Rows.weightedDirect, ChainLateProofDpDirectBound, needs
                      lo : forall k i, 3 <= i+1 -> i+1 <= 6 -> sum over p of PooledRows.charge k i p <= directTicks k i
                      hi : forall k i, 7 <= i+1 -> acrossDates direct k i <= directFee k i (directNumerator k i))
                inc : pooled incomplete <= 384789314 (LateIncompleteBound.weightedIncomplete_of_root, needs
                      LateIncompleteCell.RootBound; LateProductEndRoot.root_of_last gives RootBound from
                      checks (terminalCheck n u c = true for 7 <= n <= 28), setup (bankOK and fits) and earlier
                      (the starting-bill bound against price n u c)).
              Note: ChainLateProofDpWeightedClose imports Uniform2754ChainLateProofDpSharedRows, a generated module
              (generators/Uniform2754ChainLateProofDpSharedRows.py, built from SharedPrices.txt), so it has no
              checked-in source file; it is produced at build time.
  retained    sum of retainedAt <= warm+terminal+123/1000   proved here via BankLoad.packed_route_retained
              Plan constructor for the warm grid: LightGridPlan BankLoad.PackedPlan.ofGrid (width policy K, cuts,
              flight, depth, base, room). It carries the premise now : Current (ChainRimWarmIdle), which is false
              as an equality at released 7 0 1 false with flag true (endUnits 8 against Warm.units 4); the warm
              owner decides the fix, so every PackedPlan built this way is conditional on it until then.
              Flight premise (loads 19 and later): LightFlight (nine late loads, three widths, from W7 allStages) and
              LightStreamFlight (instantiation at q19..q28; with the W7 stream overlay, take late.cuts and
              late.flight). Row caps instead of the pooled ceiling: LightPlanRows BankLoad.PackedPlan.ofRows.
              late: W6 Late.Rows.weightedLateClosed (Uniform2754ChainLateProofDpWeightedFinal, branch w6-late-assembly)
              has the exact late type, so packed_route_batchedFit_from_five three later (D1.paid_active bills check)
              Late.Rows.weightedLateClosed plan deep needs no wrapper; only three, later (W4 Paid), plan and deep
              remain external.
              Final call (use site, with the overlays w2-three, w4-kh, w6-complete-prefix 88cafe22, w6-late-assembly
              375d6f7b, w7 a1187563 and pairrate 03c2623b): packed_route_batchedFit_from_five three later with
              later from CompleteInvoice.completeBooked (four : Paid 0 ..., rows : route obligations O and P,
              conclusion totalCost otherRows <= (Prices.targets exactRows).complete, the complete field), incomplete
              from D1.paid_active, late from Late.Rows.weightedLateClosed, retained from
              BankLoad.retained_of_warm_terminal (WarmTail.warmRetained warmCurrent%) (natural_terminal_of_mirrors
              late.cuts late.flight fittedBase% ...) room with the sum of caps at most 117578906000, and deep as the
              explicit premise.
              Row checks of a plan: LightPlanSix PackedPlan.ofSix (row-cap plan; load three from rows b < 6,
              its neutral stage-six price and neutral bases via LightThreeRows three_checked_of_six, later loads
              by the mirror premise of LightMixedSix mixed_checked_of_six); LightProbeRow bill_le_of_probe moves a
              row bound from an unpacked probe base (LightBillCongr, LightChainCongr) to the fitted load.
              Row facts for the base menus: the row b = 7 of any fitted load ignores base and last (LightBaseFree
              FittedLoad.bill_seven, bill_seven_base); load three has bill row 7 equal to zero, so its checks reduce
              to b < 7 (LightThreeSeven FittedLoad.three_checked_of_lt_seven). Validity needs no condition on base
              (packed_valid, three_valid); base only enters through the row caps. Planned source of base:
              Uniform2754LightBaseMenus Sources.BaseMenus.base (W6), not yet on a branch.
              Alternative closing route for retained: LightBankFinal Physical.bank_route_batchedFit takes any certified
              mirror-bank family per load with per-load caps (BankLoad.retained_of_bank_caps, LightMixedLoads), which is
              the interface for the equality-based mirrors.
`Physical.fit` takes this bound to the ledger with the deep, cap and pool hypotheses; it lives in
`ChainPhysicalInvoiceFit`, which is not imported here. No `sorry`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk
open Bands.Cohorts.ChainRim.Adjusted.Tight.Bulk.Capped (grid)
open PhysicalSum.ChainRim.Temperature (Current)
open Forward
open RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open Paired.Duty.Numeric Reuse Reuse.Later
noncomputable section

namespace BankLoad

/-- Everything the packed route needs besides the price record itself. -/
structure PackedPlan
    {X : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Quote}
    (p : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Prices X) where
  now : Current
  K : GridInvoice.WidthPolicy
  Y : GridInvoice.Values
  good : GridInvoice.Accepted grid K Y
  cuts : Thresholds
  flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t
  depth : ℕ
  base : Fin 28 → Fin 3 → ℕ → Menu
  room : GridInvoice.charge grid K Y +
    (FittedLoad.pooledCeiling (mixedLoads cuts depth base) : ℚ) / 10^9 ≤ p.warm + p.terminal

theorem PackedPlan.retained
    {X : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Quote}
    {p : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Prices X}
    (plan : PackedPlan p) :
    (∑ i : Fin 26, retainedAt i) ≤ p.warm + p.terminal + 123/1000 :=
  packed_route_retained p plan.now plan.good plan.cuts plan.flight plan.depth plan.base plan.room

/-- A plan from the split upper-row caps: the pooled proof is `mixed_pooled_le_of_upper`. -/
def PackedPlan.ofUpper
    {X : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Quote}
    {p : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Prices X}
    (now : Current) {K : GridInvoice.WidthPolicy} {Y : GridInvoice.Values}
    (good : GridInvoice.Accepted grid K Y)
    (cuts : Thresholds)
    (flight : ∀ t : Fin 28, 19 ≤ t.val → Reuse.Check grid cuts t)
    (depth : ℕ) (base : Fin 28 → Fin 3 → ℕ → Menu)
    (r : Fin 28 → Fin 3 → ℕ → Menu) (rows : Fin 28 → ℕ → ℕ → ℕ) (cap : Fin 28 → ℕ)
    (same : ∀ t : Fin 28, 2 ≤ t.val → ∀ i, ∀ m ≤ 6, ∀ g, ∀ j < 4,
      r t i m g j = (mixedLoads cuts depth base t).base i m g j)
    (last : ∀ t : Fin 28, 2 ≤ t.val → ∀ i,
      TerminalPrice (t.val+1) (r t i 0) (mixedLoads cuts depth base t).last)
    (steps : ∀ t : Fin 28, 2 ≤ t.val → ∀ i, ∀ m < 6,
      Stage (Event.width i) (7-(m+1)) (t.val+1) (r t i (m+1)) (r t i m))
    (checked : ∀ t : Fin 28, 2 ≤ t.val → ∀ b < 8, ∀ i < 3,
      ((TicketInputs.ofGrid t (mixedLoads cuts depth base t).cuts
        (mixedLoads cuts depth base t).first (r t)).bill t b i).2 ≤ rows t b i)
    (totals : ∀ t : Fin 28, 2 ≤ t.val →
      ((List.range 24).map fun j => rows t (j/3) (j%3)).sum ≤ cap t * 10^6)
    (room : GridInvoice.charge grid K Y + ((∑ t, cap t : ℕ) : ℚ) / 10^9 ≤ p.warm + p.terminal) :
    PackedPlan p :=
  { now := now, K := K, Y := Y, good := good, cuts := cuts, flight := flight, depth := depth, base := base
    room := le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (by exact_mod_cast mixed_pooled_le_of_upper cuts flight depth base r rows cap same last steps checked totals)
      (by positivity))) room }

end BankLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open scoped Classical
noncomputable section

theorem packed_route_physicalLow (p : Prices exactRows)
    (three : totalCost tripleRows ≤ p.three)
    (complete : totalCost otherRows ≤ p.complete)
    (incomplete : totalCost gapRows ≤ p.gap)
    (late : Edge.late * 10^6 ≤ p.late)
    (plan : Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources.BankLoad.PackedPlan p) :
    smallBill deepRate ≤ p.total / 10^6 :=
  physicalLow p three complete incomplete late plan.retained

#print axioms packed_route_physicalLow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
