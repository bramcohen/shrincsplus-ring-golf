import Uniform2754OrdinaryHistoryProbePickBandsMarkedRoll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


theorem markExpand (g : H → Status) (u b : ℕ) (f : ℕ → ℕ → ℕ → ℚ) :
    byCount g u b f =
      ∑ x ∈ (layer b 2 g).powerset,charge g u b x *
        ∑ y ∈ (layer b 3 g).powerset,charge g u b y *
          ∑ z ∈ (old g b).powerset,charge g u b z *
            f (x.card+y.card+z.card) x.card (x ∩ marks b 2 g).card := by
  unfold byCount eligible
  rw [Assignment.subPairs (disj b g).1]
  refine sum_congr rfl fun x hx => ?_
  rw [Assignment.subPairs (disj b g).2,mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun z hz => ?_
  have dx := mem_powerset.mp hx
  have dy := mem_powerset.mp hy
  have dz := mem_powerset.mp hz
  have yz := (disj b g).2.mono dy dz
  have xyz := (disj b g).1.mono dx (union_subset_union dy dz)
  have eq : (x ∪ (y ∪ z)) ∩ layer b 2 g = x := by
    ext i
    constructor
    · intro h
      obtain ⟨v,l⟩ := mem_inter.mp h
      exact (mem_union.mp v).resolve_right (fun t =>
        disjoint_left.mp (disj b g).1 l (union_subset_union dy dz t))
    exact fun h => mem_inter.mpr ⟨mem_union_left _ h,dx h⟩
  have mark : (x ∪ (y ∪ z)) ∩ marks b 2 g = x ∩ marks b 2 g := by
    calc
      _ = ((x ∪ (y ∪ z)) ∩ layer b 2 g) ∩ marks b 2 g := by
        rw [inter_assoc,inter_eq_right.mpr (within b 2 g)]
      _ = _ := by rw [eq]
  rw [mark,eq,card_union_of_disjoint xyz,card_union_of_disjoint yz,←Nat.add_assoc]
  unfold charge
  rw [prod_union xyz,prod_union yz]
  ring


#print axioms markExpand
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def planned (S : Marked) (n : ℕ) (rate : ℚ) (f : ℕ → ℕ → ℕ → ℚ) :=
  dualScan S.base.two S.two fun i p =>
    dualScan S.base.three S.three fun j _ =>
      scan n (unit n rate) fun l => f (i+j+l) i p

theorem plannedBound (hu : Width u) (h : Well b g) {rate : ℚ} (on : 1 ≤ rate)
    (pend : 4096 * startRate u b ≤ rate) (f : ℕ → ℕ → ℕ → ℚ) (pos : ∀ i j z,0 ≤ f i j z) :
    byCount g u b f ≤ planned (detail b g) (old g b).card rate f := by
  have ordinary (i : ℕ) : 0 ≤ unit (old g b).card rate i := by
    have : 0 ≤ rate := le_trans (by norm_num) on
    unfold unit
    positivity
  rw [markExpand,planned]
  refine dualBound hu h 2 _ (fun _ _ =>
    dualNN fun _ _ => scanNN ordinary fun _ => pos ..) _ ?_
  intro x _
  refine dualBound hu h 3 _ (fun _ _ => scanNN ordinary fun _ => pos ..) _ ?_
  intro y _
  exact scanBound (oldMajor h on pend) (fun _ => pos ..)

def taggedEstimate (u k n : ℕ) (b : Fin 11) (m : Mask) (s : Marked) (V : Trace) :=
  planned s (n-s.base.size) (max 1 (4096*startRate u b.val)) (mixedPrice u k b m s.base.lit V)

theorem tagBound (hu : Width u) (b : Fin 11) (h : Well b.val g) (m : Mask) (k : ℕ)
    (V : Trace) (pos : ∀ j n t c z,0 ≤ V j n t c z) :
    taggedRoll g u k b m V ≤ taggedEstimate u k (Fintype.card H) b m (detail b.val g) V := by
  have eq : Fintype.card H - (detail b.val g).base.size = (old g b.val).card := by
    change Fintype.card H - (state b.val g).size = _
    have := countTotal g b.val
    omega
  rw [taggedEstimate,eq]
  refine (byMarks b h m u k V pos).trans (plannedBound hu h (le_max_left ..) (le_max_right ..) _ ?_)
  intro n t c
  unfold mixedPrice
  split
  · exact le_max_left ..
  exact le_rfl

#print axioms tagBound
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
