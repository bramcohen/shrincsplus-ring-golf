import Uniform2754OrdinaryHistoryProbePickBandsKernel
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


def allowed (g : H → Status) (b : ℕ) (r : H → Run) :=
  ∀ j ∈ entered g r, j ∉ layer b 1 g ∧ (j ∈ layer b 2 g → 2 ≤ (r j).first)

theorem validRow (b : Fin 11) (h : Well b.val g) (m : Mask)
    (ok : transition g u b m r ≠ 0) : allowed g b.val r := by
  intro j hj
  constructor
  · intro one
    unfold layer at one
    split at one
    · have p := lastRetained h b rfl m ok (b.val-1) (by omega)
      rw [retained _ (by omega)] at p
      have z : j ∈ released (b.val-1) g \ entered g r := by rw [p];exact one
      exact (mem_sdiff.mp z).2 hj
    exact notMem_empty _ one
  intro two
  unfold layer at two
  split at two
  · exact restricted h b rfl m ok (b.val-2) (by omega) j two hj
  exact (notMem_empty _ two).elim

def whenPaid (g : H → Status) (_u : ℕ) (b : Fin 11) (m : Mask) (r : H → Run) :=
  if allowed g b.val r then unitTransition g b m r else 0

theorem upper (b : Fin 11) (h : Well b.val g) (m : Mask) (u : ℕ) (r : H → Run) :
    transition g u b m r ≤ charge g u b.val (entered g r) * whenPaid g u b m r := by
  unfold whenPaid
  split
  · rw [splitTransition]
    exact mul_le_mul_of_nonneg_right (topTicket h u r) (unitNonneg ..)
  rename_i off
  rw [mul_zero]
  exact le_of_eq (Classical.byContradiction fun p => off (validRow b h m p))

def slice (g : H → Status) (u : ℕ) (b : Fin 11) (m : Mask) (S : Finset H)
    (V : ℕ → ℚ) :=
  ∑ r ∈ (Wide.available u b.val g).filter (fun r => entered g r = S),
    whenPaid g u b m r * V (live (moved b.val g r)).card

theorem splitRoll (b : Fin 11) (h : Well b.val g) (m : Mask) (u k : ℕ)
    (V : ℕ → ℕ → ℕ → ℚ) (pos : ∀ j n t,0 ≤ V j n t) :
    roll g u k b m V ≤
      ∑ S : Finset H,charge g u b.val S * (if S.card < k then
        slice g u b m S (fun j => V j S.card (S ∩ layer b.val 2 g).card) else 0) := by
  have mem : ∀ r ∈ Wide.available u b.val g, entered g r ∈ (univ : Finset (Finset H)) :=
    fun _ _ => mem_univ _
  unfold roll
  rw [←sum_fiberwise_of_maps_to mem]
  refine sum_le_sum fun S _ => ?_
  by_cases small : S.card < k
  · rw [if_pos small,slice,mul_sum]
    refine sum_le_sum fun r hr => ?_
    have e : entered g r=S := (mem_filter.mp hr).2
    have a : activations g r=S.card := congrArg Finset.card e
    rw [a,if_pos small,late,e,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (by rw [←e];exact upper b h m u r) (pos ..)
  rw [if_neg small,mul_zero]
  refine le_of_eq (sum_eq_zero fun r hr => ?_)
  have a : activations g r=S.card := congrArg Finset.card (show entered g r=S from (mem_filter.mp hr).2)
  rw [a,if_neg small,mul_zero]

#print axioms splitRoll
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def scan (n : ℕ) (p : ℕ → ℚ) (f : ℕ → ℚ) :=
  ∑ i ∈ range (n+1), p i * f i

def major (g : H → Status) (u b : ℕ) (S : Finset H) (p : ℕ → ℚ) :=
  ∀ d, (∑ x ∈ powersetCard d S,charge g u b x) ≤ p d

theorem scanBound {S : Finset H} {p f : ℕ → ℚ} (h : major g u b S p)
    (pos : ∀ n,0 ≤ f n) :
    (∑ x ∈ S.powerset,charge g u b x * f x.card) ≤ scan S.card p f := by
  have mem : ∀ x ∈ S.powerset,x.card ∈ range (S.card+1) :=
    fun x hx => mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hx)))
  unfold scan
  rw [←sum_fiberwise_of_maps_to mem]
  refine sum_le_sum fun i _ => ?_
  have e : S.powerset.filter (fun x => x.card=i)=powersetCard i S := by
    ext x
    rw [mem_filter,mem_powersetCard,mem_powerset]
  rw [e]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) (pos i))
  rw [sum_mul]
  exact sum_le_sum fun x hx => le_of_eq (by rw [(mem_powersetCard.mp hx).2])

theorem majorLive (hu : Width u) (h : Well b g) (a : ℕ) :
    major g u b (layer b a g) (Assignment.agePrice (layer b a g).card) := by
  intro d
  refine Assignment.cohort (b:=b) hu h.plain h.marks _ (b-a) ?_ (fun j => high b (g j)) d
  intro j hj
  unfold layer at hj
  split at hj
  · exact (mem_filter.mp hj).2
  exact (notMem_empty _ hj).elim

def old (g : H → Status) (b : ℕ) :=
  univ \ (live g ∪ layer b 1 g ∪ layer b 2 g ∪ layer b 3 g)

def unit (n : ℕ) (rate : ℚ) (d : ℕ) := (n.choose d:ℚ) * rate^d

theorem oldMajor (h : Well b g) {rate : ℚ} (on : 1 ≤ rate)
    (pend : 4096 * startRate u b ≤ rate) :
    major g u b (old g b) (unit (old g b).card rate) := by
  have bound (j : H) (hj : j ∈ old g b) :
      4096 * (g j).rate u b (high b (g j)) ≤ rate := by
    have valid := h.ready j
    have off := (mem_sdiff.mp hj).2
    cases e : g j with
    | pending => exact pend
    | centered =>
      exact (off (mem_union_left _ (mem_union_left _ (mem_union_left _
        (mem_filter.mpr ⟨mem_univ _,by rw [e];rfl⟩))))).elim
    | released w t v k =>
      rw [e] at valid
      have lt : w < b := valid.1
      have mem (a : ℕ) (ha : w+a=b) : j ∈ layer b a g := by
        rw [layer,if_pos (by omega),show b-a=w by omega]
        exact mem_filter.mpr ⟨mem_univ _,t,v,k,e⟩
      have age : 4 ≤ b-w := by
        have o : w+1≠b := fun z => off (mem_union_left _ (mem_union_left _ (mem_union_right _ (mem 1 z))))
        have p : w+2≠b := fun z => off (mem_union_left _ (mem_union_right _ (mem 2 z)))
        have q : w+3≠b := fun z => off (mem_union_right _ (mem 3 z))
        omega
      rw [Assignment.unitOld age]
      exact le_trans (by norm_num) on
  intro d
  calc
    _ ≤ ∑ _x ∈ powersetCard d (old g b),rate^d := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨sub,card⟩ := mem_powersetCard.mp hx
      have m := prod_le_prod (s:=x) (fun j _ => mul_nonneg (by norm_num : (0:ℚ) ≤ 4096)
        ((g j).ratePos u b (high b (g j)))) (fun j hj => bound j (sub hj))
      rw [prod_const,card] at m
      exact m
    _ = _ := by rw [sum_const,nsmul_eq_mul,card_powersetCard,unit]

#print axioms scanBound
#print axioms oldMajor
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


def eligible (b : ℕ) (g : H → Status) := layer b 2 g ∪ (layer b 3 g ∪ old g b)

theorem member (ok : allowed g b r) : entered g r ⊆ eligible b g := by
  intro j hj
  by_cases two : j ∈ layer b 2 g
  · exact mem_union_left _ two
  by_cases three : j ∈ layer b 3 g
  · exact mem_union_right _ (mem_union_left _ three)
  have dark : j ∉ live g := by
    intro on
    have eq := (mem_filter.mp on).2
    rw [(mem_filter.mp hj).2.1] at eq
    contradiction
  have one := (ok j hj).1
  exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_univ _,
    by simp only [mem_union,dark,one,two,three,or_self,not_false_eq_true]⟩))

theorem skip (u : ℕ) (b : Fin 11) (m : Mask) (S : Finset H) (V : ℕ → ℚ)
    (missing : ¬ S ⊆ eligible b.val g) : slice g u b m S V = 0 := by
  refine sum_eq_zero fun r hr => ?_
  have off : ¬ allowed g b.val r := by
    intro z
    exact missing (by rw [←(mem_filter.mp hr).2];exact member z)
  rw [whenPaid,if_neg off,zero_mul]

def priceSet (g : H → Status) (u b : ℕ) (f : ℕ → ℕ → ℚ) :=
  ∑ S ∈ (eligible b g).powerset,charge g u b S * f S.card (S ∩ layer b 2 g).card

theorem bySet (b : Fin 11) (h : Well b.val g) (m : Mask) (u k : ℕ)
    (V : ℕ → ℕ → ℕ → ℚ) (pos : ∀ j n t,0 ≤ V j n t)
    (f : ℕ → ℕ → ℚ) (bound : ∀ S ⊆ eligible b.val g,S.card < k →
      slice g u b m S (fun j => V j S.card (S ∩ layer b.val 2 g).card) ≤
      f S.card (S ∩ layer b.val 2 g).card) :
    roll g u k b m V ≤ priceSet g u b.val (fun n t => if n < k then f n t else 0) := by
  refine (splitRoll b h m u k V pos).trans ?_
  unfold priceSet
  rw [←sum_subset (subset_univ (eligible b.val g).powerset) (f:=fun S =>
    charge g u b.val S * (if S.card < k then
      slice g u b m S (fun j => V j S.card (S ∩ layer b.val 2 g).card) else 0)) ?_]
  · refine sum_le_sum fun S hs => mul_le_mul_of_nonneg_left ?_ ?_
    · dsimp only
      split
      · exact bound S (mem_powerset.mp hs) ‹_›
      exact le_rfl
    exact prod_nonneg fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..)
  intro S _ out
  rw [skip _ _ _ _ _ (fun z => out (mem_powerset.mpr z)),ite_self,mul_zero]

#print axioms bySet
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
