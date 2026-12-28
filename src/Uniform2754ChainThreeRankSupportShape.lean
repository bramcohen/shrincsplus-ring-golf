import Uniform2754ChainThreeRankSupport
import Uniform2754ChainThreeSlotSupportShape

/-!
Statement and proofs; built by the lead before landing.

New module (no old counterpart). Three-grid brief **WordSupply**, rank part, tightened after the
referee audit of `Uniform2754ChainThreeRankSupport` (`docs/reduction/ThreeGridLeanPlan.md`; the
script is `ranks(name,k,a)` in `docs/reduction/scripts/three_grid_exact.py`, which counts centered
runs over the 5 `initial` runs and fresh runs over the 18 others). The old support is every pair
of run words of lengths `σ.1` and `σ.2.1` over `runList4`. Here the support also requires:

* `centersCentral`: every center run is central at slot 0 (`initial j`). A centered lane at the
  source is a label whose operation starts (`stepLaws`). `view` gives a start only to a
  participant that is central at slot 0.
* `freshNonCentral`: every fresh run is not central at slot 0 (`joins`, `visit`, `send`). A
  fresh label advances to lane `a` and is a participant. `view` sends a participant to `a` only
  through `joins`/`arrives`, which come from runs that are not central at slot 0.
* `survivorsEq`: the number of runs live at slot 3, over both words, is `σ.2.2.1 = survivors`.
  Survivors count the labels that finish (`follows`/`joins`). A dark label never finishes, and a
  participant finishes exactly when its run is live at slot 3. Participants are the disjoint
  union of centers and fresh labels (`participants_eq`, `centersFresh`).

`rankPolyS d σ m` is `rankPoly d σ m` with its support filtered by `rankOk σ`, and the same
coefficient. `rankHypS` is `hr` of `polynomial_bound`. `wordSupplyShape` is the grouped table bound
from the two tightened polynomials (`SlotSupportShape.slotPolyS`).

No hypotheses: `wordSupplyShape` holds for every `g q f d n` and every menu `M`.
-/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option Elab.async false

namespace Coins.Account.CarrierFinite.RankSupportShape
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Paired Wide.Repair.Hybrid Paths SlotSupport
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

/-! ### What `view` gives one label -/

theorem viewStart (r : Run) (vs : List Visit) (h : (view r vs).starts = true) :
    (r.atSlot 0).central = true := by
  unfold view at h
  by_cases dk : r = .dark
  · rw [if_pos dk] at h
    rcases vs with _ | ⟨v,_⟩
    · simp [Operation.starts] at h
    · by_cases e : v.now <;> simp [e,Operation.starts] at h
  · rw [if_neg dk] at h
    split_ifs at h <;> simp_all [Operation.starts]

theorem viewFresh (r : Run) (vs : List Visit) (dk : r ≠ .dark) (t : Bool) (y : Lane)
    (h : (view r vs).advances t y = .a) : (r.atSlot 0).central = false := by
  unfold view at h
  rw [if_neg dk] at h
  split_ifs at h <;> simp_all [Operation.advances]

theorem viewFinishDark (vs : List Visit) : (view .dark vs).finishes = false := by
  unfold view
  rw [if_pos rfl]
  rcases vs with _ | ⟨v,_⟩
  · rfl
  · by_cases e : v.now <;> simp [e,Operation.finishes]

theorem viewFinishLive (r : Run) (vs : List Visit) (dk : r ≠ .dark) :
    (view r vs).finishes = (r.atSlot 3).live := by
  unfold view
  rw [if_neg dk]
  split_ifs <;> simp_all [Operation.finishes]

/-! ### Live counts over ribbons -/

/-- Runs live at slot 3 in a run word. -/
def liveCount (l : List Run) : ℕ := (l.map fun r => if (r.atSlot 3).live then 1 else 0).sum

theorem liveRibbon (Y : Fin n → Run) (A : Finset (Fin n)) :
    liveCount (ribbon Y A) = ∑ i ∈ A, if ((Y i).atSlot 3).live then 1 else 0 := by
  unfold liveCount ribbon
  rw [List.map_map,show (∑ i ∈ A, if ((Y i).atSlot 3).live then 1 else 0) =
      ∑ i ∈ (A.sort (· ≤ ·)).toFinset, (if ((Y i).atSlot 3).live then 1 else 0) by
    rw [sort_toFinset],List.sum_toFinset _ (sort_nodup _ _)]
  rfl

/-! ### The three shape facts of a live strip -/

theorem centersCentral {t : Colors.Strip} (ht : t ∈ strips g q f d M z p σ) :
    ∀ r ∈ t.centers, (r.atSlot 0).central = true := by
  obtain ⟨b,⟨⟨u,src,_,rfl⟩,_,_⟩,rfl⟩ := mem_strips.mp ht
  subst src
  intro r hr
  change r ∈ ribbon u.run (find (u.source g d) .centered) at hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  have m := (mem_filter.mp ((mem_sort _).mp hi)).2
  simp only [Leg.source,earlier] at m
  exact viewStart (u.run i) (u.visits g d i) (((stepLaws _ _ _).1).mp m)

theorem freshNonCentral {t : Colors.Strip} (ht : t ∈ strips g q f d M z p σ) :
    ∀ r ∈ t.fresh, (r.atSlot 0).central = false := by
  obtain ⟨b,⟨⟨u,src,_,rfl⟩,_,_⟩,rfl⟩ := mem_strips.mp ht
  subst src
  intro r hr
  change r ∈ ribbon u.run (find (u.source g d) .a ∩ participants u.run) at hr
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hr
  obtain ⟨ma,mp⟩ := mem_inter.mp ((mem_sort _).mp hi)
  have a := (mem_filter.mp ma).2
  have dk := (mem_filter.mp mp).2
  simp only [Leg.source,earlier] at a
  exact viewFresh (u.run i) (u.visits g d i) dk _ _ a

theorem survivorsEq {t : Colors.Strip} (ht : t ∈ strips g q f d M z p σ) :
    liveCount t.centers + liveCount t.fresh = σ.2.2.1 := by
  obtain ⟨b,⟨hb,_,hs⟩,rfl⟩ := mem_strips.mp ht
  have x : (chart g d b).real g q f d M z := ⟨b,hb,rfl⟩
  have pe := participants_eq x
  obtain ⟨u,src,_,rfl⟩ := hb
  subst hs src
  change participants u.run = find (u.source g d) .centered ∪
    (find (u.source g d) .a ∩ participants u.run) at pe
  change liveCount (ribbon u.run (find (u.source g d) .centered)) +
      liveCount (ribbon u.run (find (u.source g d) .a ∩ participants u.run)) =
    ∑ i, takeBit ((u.kinds g d i).finishes = true)
  have dj : Disjoint (find (u.source g d) .centered) (find (u.source g d) .a ∩ participants u.run) :=
    centersFresh (x:=chart g d (groupOf g d u))
  rw [liveRibbon,liveRibbon,← sum_union dj,← pe]
  rw [← sum_subset (subset_univ (participants u.run)) fun i _ hi => by
    have dk : u.run i = .dark := by simpa [participants] using hi
    change takeBit ((view (u.run i) (u.visits g d i)).finishes = true) = 0
    rw [dk,viewFinishDark]
    rfl]
  refine sum_congr rfl fun i hi => ?_
  have dk := (mem_filter.mp hi).2
  change _ = takeBit ((view (u.run i) (u.visits g d i)).finishes = true)
  rw [viewFinishLive _ _ dk]
  rfl

/-! ### The tightened rank polynomial -/

/-- The run test of a shape: central centers, non-central fresh runs, survivors. -/
def rankOk (σ : CarrierAccept.Shape) (w : RankWord) : Prop :=
  (∀ r ∈ w.1, (r.atSlot 0).central = true) ∧ (∀ r ∈ w.2, (r.atSlot 0).central = false) ∧
    liveCount w.1 + liveCount w.2 = σ.2.2.1

def rankPolyS (d : ℕ) (σ : CarrierAccept.Shape) (m : Mask) : Polynomial RankWord where
  support := (RankSupport.wordsOf σ.1 ×ˢ RankSupport.wordsOf σ.2.1).filter (rankOk σ)
  coeff w := max 0 (RankSupport.rankCoef d m w / (σ.2.1.factorial : ℚ))
  nn _ _ := le_max_left _ _

theorem rankHypS : ∀ (z : Lanes n) p σ t, t ∈ strips g q f d M z p σ →
    runs (rankKey t) ∈ (rankPolyS d σ t.mask).support ∧
      rankFee σ (rankKey t) ≤ (rankPolyS d σ t.mask).coeff (runs (rankKey t)) := by
  intro z p σ t ht
  have h := RankSupport.rankHyp z p σ t ht
  exact ⟨mem_filter.mpr ⟨h.1,centersCentral ht,freshNonCentral ht,survivorsEq ht⟩,h.2⟩

/-- WordSupply, tightened: the grouped table bound from `rankPolyS` and `slotPolyS`. -/
theorem wordSupplyShape :
    BinBound (n:=n) g q f d M
      (fun p σ => ∑ m ∈ masks, (rankPolyS d σ m).value *
        (SlotSupportShape.slotPolyS g q f d M n p σ m).value) :=
  SlotSupportShape.wordBoundS (fun σ m => rankPolyS d σ m) rankHypS

end Coins.Account.CarrierFinite.RankSupportShape
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
#print axioms Coins.Account.CarrierFinite.RankSupportShape.viewStart
#print axioms Coins.Account.CarrierFinite.RankSupportShape.viewFresh
#print axioms Coins.Account.CarrierFinite.RankSupportShape.viewFinishDark
#print axioms Coins.Account.CarrierFinite.RankSupportShape.viewFinishLive
#print axioms Coins.Account.CarrierFinite.RankSupportShape.liveRibbon
#print axioms Coins.Account.CarrierFinite.RankSupportShape.centersCentral
#print axioms Coins.Account.CarrierFinite.RankSupportShape.freshNonCentral
#print axioms Coins.Account.CarrierFinite.RankSupportShape.survivorsEq
#print axioms Coins.Account.CarrierFinite.RankSupportShape.rankHypS
#print axioms Coins.Account.CarrierFinite.RankSupportShape.wordSupplyShape
