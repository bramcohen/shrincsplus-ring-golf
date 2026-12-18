import Uniform2754HighLoadCarrierSupply
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000

/-! `BinBound` with the bin mass, the bin shape and availability written out.

`g` and `M` stay arguments. No generator in trade2755 pins them: the archived rolling tables
(`pack_rank_terminal.py`, `Uniform2754HighSourceRolling{Archive,Book,SparseBook}.py`) price
terminal censuses from aggregated rank kernels and never produce a `Rolling.Step`, a stopping
policy or an owner budget. -/

namespace Coins.Account.CarrierBins
open Rolling Colors CarrierPaid CarrierRolled CarrierAccept CarrierSupply Wide.Repair.Hybrid

variable {n : ℕ}

/-- The block mass of a bin, written out: rank times marker over the strip scale.

* rank `= Body.ranks` (ChainRepairPhysicalBody.lean:31) `= rankMass d * ∏ runPart`, where
  `Leg.rankMass` (ChainRepairPhysicalFold.lean:43) is the average over `Paired.Row (Fin n) (d/4)`
  of the indicator `mask = holesRow (d/4) run y`, and `runPart` (ChainRepairPhysicalChannels.lean:23)
  is `1` on a dark run and `2^-(finalBit-first)` otherwise.
* marker `= Body.marks` (ChainRepairPhysicalBody.lean:32) `= chargeList d mask row * ∏ usedPart`,
  where `chargeList` (ChainRepairPhysicalBlock.lean:20) multiplies `Record.cost`
  (ChainRepairPhysicalRecord.lean:21: `1` for a direct record, `ticketCost` of its packet,
  ChainRepairPhysicalPacked.lean:26, for an ordered one), and `usedPart`
  (ChainRepairPhysicalChannels.lean:30) is `markPart` of the visits on a dark run and `1`
  otherwise, with lane `.b` on the marked set `M` and `.none` elsewhere.
* scale `= perm (stType (Bin.sheet g d b)) * fresh!`, with `perm` at ChainRepairPhysicalBuckets.lean:25,
  `stType` at ChainRepairPhysicalSplit.lean:26 and `Bin.sheet` at ChainRepairPhysicalPools.lean:26.
  `fresh` is the number of lanes whose operation `view run visits`
  (ChainRepairPhysicalPoolView.lean:40) has `fresh = true`. -/
def binMass (g d : ℕ) (b : Bin n) : ℚ :=
  (b.Y.demo.rankMass d * ∏ i,runPart (b.Y.run i)) *
    ((chargeList d b.Y.mask b.Y.row *
        ∏ i,usedPart (b.Y.run i) (b.Y.demo.visits g d i) (if i∈b.M then Lane.b else Lane.none)) /
      ((perm (stType (b.sheet g d)):ℚ) *
        ((∑ i,takeBit ((b.Y.ops g d i).fresh=true)).factorial:ℚ)))

/-- The shape of a bin, written out: five counts over the lanes of the operations
`Body.ops g d` and the size of the marked set. -/
def binShapeOf (g d : ℕ) (b : Bin n) : CarrierAccept.Shape :=
  (∑ i,takeBit ((b.Y.ops g d i).starts=true),∑ i,takeBit ((b.Y.ops g d i).fresh=true),
   ∑ i,takeBit ((b.Y.ops g d i).finishes=true),∑ i,takeBit ((b.Y.ops g d i).tags=true),
   ∑ i,takeBit (b.Y.ops g d i=.early),b.M.card)

theorem massEq (g d : ℕ) (b : Bin n) : CarrierAccept.massOf (binBlock g d b) = binMass g d b := by
  unfold CarrierAccept.massOf binBlock binMass
  rfl

theorem shapeEq (g d : ℕ) (b : Bin n) : shapeOf (binBlock g d b) = binShapeOf g d b := by
  unfold shapeOf binBlock binShapeOf
  rfl

/-- The bin of a valid leg, with availability written out. -/
def legBin (g q f d : ℕ) (M : Policies) (z : Lanes n) (b : Bin n) : Prop :=
  ∃ u : Leg n,u.source g d=z ∧
    (u.run ∈ traces (participants u.run) ∧
      strict (M d (demand u.next)) g q f d u.mask (participants u.run) u.row ∧
      schema (M d (demand u.next)) g q f d u.mask (participants u.run) u.row ∧
      (∀ i,(u.kinds g d i).agrees (u.next i)) ∧
      ∃ j : Fin 11,4*j.val=d ∧ ∃ y : Paired.Row (Fin n) j,u.mask=holesRow j u.run y) ∧
    groupOf g d u=b

theorem legBinIff (g q f d : ℕ) (M : Policies) (z : Lanes n) (b : Bin n) :
    legBin g q f d M z b ↔ b.available g q f d M z := Iff.rfl

/-- **The open estimate, written out.**

Fix a date `d`, the owner budget `g`, the stopping policies `M`, `q` and `f`. For every labeling
`z : Lanes n` of the `n` lanes, every census `p` and every shape `σ`, take any finite set `V` of
bins such that each `b ∈ V`

* comes from a leg `u : Leg n` (ChainRepairPhysicalFold.lean:23: runs `u.run : Fin n → Run`,
  a mask `u.mask : List (Fin 4)`, record rows `u.row : List (Record (Fin n))`,
  ChainRepairPhysicalRecord.lean:11, and next lanes `u.next`) with
  - `u.source g d = z` (`Leg.source`, Fold.lean:34, through `earlier`,
    ChainRepairPhysicalBackward.lean:24, of the operations `view (run i) (readRow g d i mask row)`,
    Fold.lean:32-33 and ChainRepairPhysicalItinerary.lean:16),
  - the runs in `traces (participants run)` (ChainRepairLayers.lean:29, ChainRepairPhysicalMask.lean:22):
    dark outside the participants, from `runList4` on them,
  - the record rows `strict` (ChainRepairPhysicalChosen.lean:16, record by record
    `Record.allowed`, Chosen.lean:12) and `schema` (ChainRepairPhysicalSchema.lean:30, record by
    record `Record.fits`, Schema.lean:26, through `route`, Schema.lean:17, and `bag`, Schema.lean:11)
    for the policy menu `M d (demand next)` (`demand`, ChainRepairPhysicalAdaptive.lean:19;
    `Policies`, Adaptive.lean:20; `Menu`, ChainRepairPhysicalBlock.lean:12; `Policy` and `stop`,
    ChainRepairPhysicalStrategy.lean:11-12) and the quota `quota s q f d` (ChainRepairQuota.lean:12),
  - every operation agreeing with its next lane,
  - the mask equal to `holesRow j run y` (ChainRepairPhysicalRankMean.lean:23) for `4*j = d` and
    some `y : Paired.Row (Fin n) j`,
  - and `b = groupOf g d u` (ChainRepairPhysicalBin.lean:28);
* has census `b.P = p` and shape `binShapeOf g d b = σ`;

and such that the strips `(anon z (chart g d b)).strip` of distinct bins of `V` are distinct
(ChainRepairPhysicalAnonymous.lean:42, ChainRepairPhysicalChart.lean:36: the ribbons of the
centered and the fresh participants, the mask, the record sketches, the sizes and the block).
Then `∑ b ∈ V, binMass g d b ≤ B p σ`. -/
def BinBoundOpen (g q f d : ℕ) (M : Policies) (B : Census → CarrierAccept.Shape → ℚ) : Prop :=
  ∀ z : Lanes n,∀ p : Census,∀ σ : CarrierAccept.Shape,∀ V : Finset (Bin n),
    (∀ b∈V,legBin g q f d M z b ∧ b.P=p ∧ binShapeOf g d b=σ) →
    Set.InjOn (fun b => (anon z (chart g d b)).strip) V →
    (∑ b∈V,binMass g d b) ≤ B p σ

theorem binBoundOpen_iff (g q f d : ℕ) (M : Policies) (B : Census → CarrierAccept.Shape → ℚ) :
    BinBoundOpen (n:=n) g q f d M B ↔ BinBound (n:=n) g q f d M B := by
  unfold BinBoundOpen BinBound
  simp only [legBinIff,←shapeEq,←massEq]

#print axioms massEq
#print axioms shapeEq
#print axioms binBoundOpen_iff
end Coins.Account.CarrierBins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
