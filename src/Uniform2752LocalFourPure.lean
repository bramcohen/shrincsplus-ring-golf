import Uniform2752LocalFourChecked
import Uniform2752LocalFourTariffs
import Uniform2754ChainRimWarmPure

/-! Statement and proofs; built by the lead before landing.

LocalFour section 4, sixth step: `onePair1`, `realized1` and `tariffsFromRun1` are `onePair`,
`realized` and `tariffsFromRun` for the second bound: `checked1` replaces `checked`, the idle
quote `IdleBound1` replaces `IdleBound`, and the boards are `netPlain1`, `netShift1`. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 680000
set_option maxRecDepth 14000

variable {H : Type} [Fintype H] [DecidableEq H]
open ChainRim.PackedRow Signed
variable {g : H → Status} {r : H → Choice} {b : H → Run} {d : Fin 4} {u w : ℕ}
variable {h : Clear g r b}
open Wide.History2754.Draws

theorem onePair1 (idle : IdleBound1 u g r b) (p : Prices h d) (hu : Width u) (dom : Paired.History2754Arrival.domain 7 g)
    (size : Fintype.card H ≤ 28) (fresh0 : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ) / 2048)
    {t : Scored H} {tags : List ℕ} {A Z : Chart} {a z : Cards}
    (ts : Stamped t tags) (sa : Shows A a) (sz : Shows Z z)
    (lo : ∀ i,∀ v ∈ A.menu i,d.val ≤ v.d.val) (x : Row H 8) :
    netPlain1 u d g r b x t A Z ≤ finalPrice (p.ctx w) d false tags a z ∧
    netShift1 u d g r b x t A Z ≤ finalPrice (p.ctx w) d true tags a z := by
  obtain ⟨tag,ht,L,rfl⟩ := ts
  obtain ⟨K,rfl⟩ := sa
  obtain ⟨M,rfl⟩ := sz
  have starts := activeStart hu dom h d
  have pos : ∀ i, 0 ≤ charge g r b d i := fun _ => by unfold charge;positivity
  have rev : (M.list.map Z.menu).reverse = M.reverse.list.map Z.menu :=
    (List.map_reverse ..).symm
  unfold finalPrice
  rw [rev]
  constructor
  · refine checked1 d _ _ A Z h _ _ w starts pos (ChainRim.partition h d) fresh0 size idle lo _
      (plainPrice d A Z ht) _ ?_
    let T := L.joint K
    refine Temperature.canonicalLift h d w A Z (plainCosts (a:=t) d A tag) T.list M.reverse.list T.unique T.all M.reverse.unique
      M.reverse.all ?_ p.payment p.covers p.cs p.partitioned (plainEq (p.ctx w) d (a:=t) tag A Z L K M.reverse).le
    rintro (i|j)
    · exact PackedRow.firstPositive d false (tag i)
    exact sum_nonneg (s:=A.menu j) (f:=fun t => earlyUnit t true) fun _ _ => feeNN ..
  refine checked1 d _ _ A Z h _ _ w starts pos (ChainRim.partition h d) fresh0 size idle lo _
    (shiftPrice d A Z ht) _ ?_
  let T := (PackedRow.pin.joint L).joint K
  refine Temperature.canonicalLift h d w A Z (shiftCosts (a:=t) d A tag) T.list M.reverse.list T.unique T.all M.reverse.unique
    M.reverse.all ?_ p.payment p.covers p.cs p.partitioned (shiftedEq (p.ctx w) d (a:=t) tag A Z L K M.reverse).le
  rintro ((i|j)|k)
  · exact feeNN (28+d.val) 0 {0} true
  · exact PackedRow.firstPositive d true (tag j)
  exact sum_nonneg (s:=A.menu k) (f:=fun t => earlyUnit t true) fun _ _ => feeNN ..



theorem realized1 (idle : IdleBound1 u g r b) (p : Prices h d) (hu : Width u) (dom : Paired.History2754Arrival.domain 7 g)
    (size : Fintype.card H ≤ 28) (fresh0 : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ)/2048)
    (q : ℕ) (m : Mask) (s : Selection) (x : Row H 8) :
    atRow q d m r b s (netPlain1 u d g r b) (netShift1 u d g r b) x ≤
      run (p.ctx w) q (fineLimit b) (∑ j,withheld d (r j))
        (fun i => laterDue q (Ordinary2754.cap q) i r) d m (maskOf 8 (Choice.plain ∘ b) x) s := by
  unfold atRow contest run
  dsimp only
  apply add_le_add
  · apply scores
    intro t ns ht
    unfold menuFare oneMask beginQuote
    refine stackBound _ _ _ _ _ _ _ ?_
    intro A a ha sa
    refine fineBound _ _ _ _ _ _ _ _ ?_
    intro Z z hz sz
    exact (onePair1 idle p hu dom size fresh0 ht sa sz
      (lowerSlot (d:=d) (m:=m) (b:=b) (x:=x) (A:=A) (Z:=Z) ⟨ha,hz⟩) x).1
  · apply scores
    intro t ns ht
    unfold menuFare oneMask beginQuote
    refine stackBound _ _ _ _ _ _ _ ?_
    intro A a ha sa
    refine fineBound _ _ _ _ _ _ _ _ ?_
    intro Z z hz sz
    exact (onePair1 idle p hu dom size fresh0 ht sa sz
      (lowerSlot (d:=d) (m:=m) (b:=b) (x:=x) (A:=A) (Z:=Z) ⟨ha,hz⟩) x).2


theorem tariffsFromRun1 (idle : IdleBound1 u g r b) (p : Prices h d) (hu : Width u) (dom : Paired.History2754Arrival.domain 7 g)
    (size : Fintype.card H ≤ 28) (fresh0 : ∀ j ∈ Assignment.extra r b,∀ t : Wide.Ticket,
      t.rate u 8 (status g r b j) ≤ (slotUnits w t : ℚ)/2048)
    {q : ℕ} {m : Mask} {s : Selection} {f : Mask → ℚ}
    (bound : ∀ v,run (p.ctx w) q (fineLimit b) (∑ j,withheld d (r j))
        (fun i => laterDue q (Ordinary2754.cap q) i r) d m v s ≤ max 0 (f v)) :
    Tariffs1 u q d m g r b s f :=
  ⟨netPlain1 u d g r b,netShift1 u d g r b,fun _ _ _ _ _ => ⟨le_rfl,le_rfl⟩,
    fun x => (realized1 idle p hu dom size fresh0 q m s x).trans (bound _)⟩

#print axioms onePair1
#print axioms realized1
#print axioms tariffsFromRun1
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
