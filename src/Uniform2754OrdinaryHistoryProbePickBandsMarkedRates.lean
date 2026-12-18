import Uniform2754OrdinaryHistoryProbePickBandsMarkSlice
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


theorem majorCap {S : Finset H} {v : ℚ}
    (bound : ∀ j ∈ S,4096 * (g j).rate u b (high b (g j)) ≤ v) :
    major g u b S (unit S.card v) := by
  intro d
  calc
    _ ≤ ∑ _x ∈ powersetCard d S,v^d := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hx
      have m := prod_le_prod (s:=x) (fun j _ => mul_nonneg (by norm_num : (0:ℚ) ≤ 4096)
        ((g j).ratePos u b (high b (g j)))) (fun j hj => bound j (sub hj))
      rw [prod_const,card] at m
      exact m
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,unit]

theorem markedRates (hu : Width u) (h : Well b g) (a : ℕ) :
    major g u b (marks b a g) (unit (marks b a g).card 4) ∧
    major g u b (layer b a g \ marks b a g) (unit (layer b a g \ marks b a g).card 2) := by
  have edge (j : H) (hj : j ∈ layer b a g) :
      4096 * (g j).rate u b (high b (g j)) ≤ if j ∈ marks b a g then 4 else 2 := by
    obtain ⟨ha,p⟩ : a ≤ b ∧ j ∈ released (b-a) g := by
      unfold layer at hj
      split at hj
      · exact ⟨‹_›,hj⟩
      exact (notMem_empty _ hj).elim
    obtain ⟨t,r,m,e⟩ := (mem_filter.mp p).2
    have notLive : (g j).live=false := by rw [e];rfl
    have price := Assignment.newRate (b:=b) hu h.plain (layer b a g) hj notLive (high b (g j))
    refine price.trans ?_
    split
    · rename_i recent
      have inMark : j ∈ marks b a g := by
        rw [marks,if_pos ha]
        refine mem_filter.mpr ⟨mem_univ _,?_⟩
        rcases mem_union.mp recent with s|s <;>
          obtain ⟨i,z⟩ := (mem_filter.mp s).2 <;> rw [e] at z <;>
          exact ⟨t,by rw [e,(Status.released.inj z).2.2.1,(Status.released.inj z).2.2.2]⟩
      rw [if_pos inMark]
    split <;> norm_num
  constructor
  · refine majorCap fun j hj => ?_
    exact (edge j (within b a g hj)).trans_eq (if_pos hj)
  refine majorCap fun j hj => ?_
  exact (edge j (mem_sdiff.mp hj).1).trans_eq (if_neg (mem_sdiff.mp hj).2)

#print axioms markedRates
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def dualScan (n p : ℕ) (f : ℕ → ℕ → ℚ) :=
  scan p (unit p 4) (fun t => scan (n-p) (unit (n-p) 2) (fun e => f (t+e) t))

theorem dualNN {n p : ℕ} {f : ℕ → ℕ → ℚ} (nn : ∀ i j,0 ≤ f i j) :
    0 ≤ dualScan n p f :=
  scanNN (fun _ => by unfold unit; positivity)
    (fun _ => scanNN (fun _ => by unfold unit; positivity) fun _ => nn ..)

theorem dualBound (hu : Width u) (h : Well b g) (a : ℕ)
    (f : ℕ → ℕ → ℚ) (nn : ∀ i j,0 ≤ f i j) (V : Finset H → ℚ)
    (up : ∀ S ∈ (layer b a g).powerset,V S ≤ f S.card (S ∩ marks b a g).card) :
    (∑ S ∈ (layer b a g).powerset,charge g u b S * V S) ≤
      dualScan (layer b a g).card (marks b a g).card f := by
  let A := marks b a g
  let B := layer b a g \ A
  have sep : Disjoint A B := disjoint_left.mpr fun _ h v => (mem_sdiff.mp v).2 h
  have sub := within b a g
  have union : A ∪ B = layer b a g := by
    ext j
    rw [mem_union,mem_sdiff]
    exact ⟨fun v => v.elim (fun q => sub q) And.left,
      fun q => by by_cases z : j∈A;exact .inl z;exact .inr ⟨q,z⟩⟩
  have pair := Assignment.subPairs sep (fun S => charge g u b S * V S)
  rw [union] at pair
  rw [pair]
  obtain ⟨ma,mb⟩ := markedRates hu h a
  unfold dualScan
  rw [←card_sdiff_of_subset sub]
  have eq (x : Finset H) (hx : x ∈ A.powerset) : (∑ y ∈ B.powerset,charge g u b (x ∪ y) * V (x ∪ y)) =
      charge g u b x * ∑ y ∈ B.powerset,charge g u b y * V (x ∪ y) := by
    rw [mul_sum]
    refine sum_congr rfl fun y hy => ?_
    unfold charge
    rw [prod_union (sep.mono (mem_powerset.mp hx) (mem_powerset.mp hy)),mul_assoc]
  calc
    _ = ∑ x ∈ A.powerset,charge g u b x *
        ∑ y ∈ B.powerset,charge g u b y * V (x ∪ y) := sum_congr rfl eq
    _ ≤ _ := by
      refine topScan ma (fun _ => scanNN (fun _ => by unfold unit;positivity) (fun _ => nn ..)) _ ?_
      intro x hx
      have dx := mem_powerset.mp hx
      refine topScan mb (fun _ => nn ..) _ ?_
      intro y hy
      have dy := mem_powerset.mp hy
      have member : x ∪ y ⊆ layer b a g := (union_subset_union dx dy).trans (subset_of_eq union)
      have inter : (x ∪ y) ∩ marks b a g = x := by
        ext z
        exact ⟨fun e => (mem_union.mp (mem_inter.mp e).1).resolve_right
          (fun v => disjoint_left.mp sep (mem_inter.mp e).2 (dy v)),
          fun e => mem_inter.mpr ⟨mem_union_left _ e,dx e⟩⟩
      have p := up _ (mem_powerset.mpr member)
      rw [inter,card_union_of_disjoint (sep.mono dx dy)] at p
      exact p

#print axioms dualBound
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
