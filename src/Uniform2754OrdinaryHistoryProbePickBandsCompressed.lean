import Uniform2754OrdinaryHistoryProbePickBandsSlice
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


theorem disj (b : ℕ) (g : H → Status) :
    Disjoint (layer b 2 g) (layer b 3 g ∪ old g b) ∧
      Disjoint (layer b 3 g) (old g b) := by
  have d : Disjoint (layer b 2 g) (layer b 3 g) := by
    refine disjoint_left.mpr fun j h2 h3 => ?_
    unfold layer at h2 h3
    split_ifs at h2 h3
    all_goals try exact notMem_empty _ h2
    all_goals try exact notMem_empty _ h3
    obtain ⟨a,k,m,e⟩ := (mem_filter.mp h2).2
    obtain ⟨i,u,v,p⟩ := (mem_filter.mp h3).2
    have := (Status.released.inj (e.symm.trans p)).1
    omega
  exact ⟨disjoint_union_right.mpr ⟨d,disjoint_left.mpr (fun _ h s =>
      (mem_sdiff.mp s).2 (mem_union_left _ (mem_union_right _ h)))⟩,
    disjoint_left.mpr (fun _ h s => (mem_sdiff.mp s).2 (mem_union_right _ h))⟩

theorem expand (g : H → Status) (u b : ℕ) (f : ℕ → ℕ → ℚ) :
    priceSet g u b f =
      ∑ x ∈ (layer b 2 g).powerset,charge g u b x *
        ∑ y ∈ (layer b 3 g).powerset,charge g u b y *
          ∑ z ∈ (old g b).powerset,charge g u b z *
            f (x.card+y.card+z.card) x.card := by
  unfold priceSet eligible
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
  rw [eq,card_union_of_disjoint xyz,card_union_of_disjoint yz,←Nat.add_assoc]
  unfold charge
  rw [prod_union xyz,prod_union yz]
  ring

theorem scanNN {n : ℕ} {p f : ℕ → ℚ} (a : ∀ i,0 ≤ p i) (h : ∀ i,0 ≤ f i) :
    0 ≤ scan n p f := sum_nonneg fun i _ => mul_nonneg (a i) (h i)

theorem topScan {S : Finset H} {p f : ℕ → ℚ} (h : major g u b S p)
    (pos : ∀ n,0 ≤ f n) (V : Finset H → ℚ)
    (up : ∀ x ∈ S.powerset,V x ≤ f x.card) :
    (∑ x ∈ S.powerset,charge g u b x * V x) ≤ scan S.card p f := by
  refine le_trans ?_ (scanBound h pos)
  refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (up x hx) ?_
  exact prod_nonneg fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..)

#print axioms expand
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def estimate (a c n : ℕ) (rate : ℚ) (f : ℕ → ℕ → ℚ) :=
  scan a (Assignment.agePrice a) fun i =>
    scan c (Assignment.agePrice c) fun j =>
      scan n (unit n rate) fun l => f (i+j+l) i

theorem estimateBound (hu : Width u) (h : Well b g) {rate : ℚ} (on : 1 ≤ rate)
    (pend : 4096 * startRate u b ≤ rate) (f : ℕ → ℕ → ℚ) (pos : ∀ i j,0 ≤ f i j) :
    priceSet g u b f ≤
      estimate (layer b 2 g).card (layer b 3 g).card (old g b).card rate f := by
  have ordinary (i : ℕ) : 0 ≤ unit (old g b).card rate i := by
    have : 0 ≤ rate := le_trans (by norm_num) on
    unfold unit
    positivity
  have extra (i : ℕ) : 0 ≤ Assignment.agePrice (layer b 3 g).card i := by
    unfold Assignment.agePrice
    positivity
  rw [expand,estimate]
  refine topScan (majorLive hu h 2) (fun i =>
    scanNN extra fun j => scanNN ordinary fun l => pos _ _) _ ?_
  intro x _
  refine topScan (majorLive hu h 3) (fun j => scanNN ordinary fun l => pos _ _) _ ?_
  intro y _
  exact scanBound (oldMajor h on pend) (fun _ => pos _ _)

theorem compressed (hu : Width u) (b : Fin 11) (h : Well b.val g) (m : Mask) (k : ℕ)
    (V : ℕ → ℕ → ℕ → ℚ) (pos : ∀ j n t,0 ≤ V j n t)
    (f : ℕ → ℕ → ℚ) (nn : ∀ n t, 0 ≤ f n t)
    (bound : ∀ S ⊆ eligible b.val g,S.card < k →
      slice g u b m S (fun j => V j S.card (S ∩ layer b.val 2 g).card) ≤
      f S.card (S ∩ layer b.val 2 g).card) :
    roll g u k b m V ≤ estimate (layer b.val 2 g).card (layer b.val 3 g).card
      (old g b.val).card (max 1 (4096*startRate u b.val)) (fun n t => if n<k then f n t else 0) := by
  refine (bySet b h m u k V pos f bound).trans
    (estimateBound hu h (le_max_left ..) (le_max_right ..) _ ?_)
  intro n t
  split
  · exact nn n t
  exact le_rfl

#print axioms compressed
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
