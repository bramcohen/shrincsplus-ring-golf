import Uniform2754OrdinaryHistoryProbePickBandsCompressed
import Uniform2754OrdinaryHistoryProduct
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


def gate (v : Status) (chosen late : Prop) (r : Run) :=
  (v.live=false ∧ r≠.dark ↔ chosen) ∧ (chosen → late → 2 ≤ r.first)

theorem gateEq {S : Finset H} (sub : S ⊆ eligible b g) (r : H → Run) :
    (∀ j,gate (g j) (j∈S) (j∈layer b 2 g) (r j)) ↔
      entered g r=S ∧ allowed g b r := by
  have no (j : H) (hj : j ∈ S) : j ∉ layer b 1 g := by
    intro a
    have z := sub hj
    have single {t : ℕ} (big : 1 < t) (e : j ∈ layer b t g) : False := by
      unfold layer at e a
      split_ifs at e a
      all_goals try exact notMem_empty _ e
      all_goals try exact notMem_empty _ a
      obtain ⟨i,k,m,p⟩ := (mem_filter.mp e).2
      obtain ⟨s,l,d,q⟩ := (mem_filter.mp a).2
      have := (Status.released.inj (p.symm.trans q)).1
      omega
    rcases mem_union.mp z with two|v
    · exact single (by decide) two
    rcases mem_union.mp v with three|old
    · exact single (by decide) three
    exact (mem_sdiff.mp old).2 (mem_union_left _ (mem_union_left _ (mem_union_right _ a)))
  have entry (j : H) : j ∈ entered g r ↔ (g j).live=false ∧ r j ≠ .dark := by
    simp [entered]
  constructor
  · intro ok
    have eq : entered g r=S := by ext j;exact (entry j).trans (ok j).1
    refine ⟨eq,fun j hj => ?_⟩
    rw [eq] at hj
    exact ⟨no j hj,(ok j).2 hj⟩
  rintro ⟨eq,ok⟩ j
  subst S
  exact ⟨(entry j).symm,fun z => (ok j z).2⟩

def still (v : Status) (r : Run) := if r=.dark then v.live else (r.atSlot 3).live

theorem remain (b : ℕ) (g : H → Status) (r : H → Run) :
    live (moved b g r) = univ.filter (fun j => still (g j) (r j)=true) := by
  ext j
  simp only [live,mem_filter,mem_univ,true_and]
  have same (v : Status) (x : Run) (mark : Bool) :
      (v.after b (.plain x) mark).live = still v x := by
    unfold Status.after
    split_ifs with h l
    · exact (if_pos h : still v x = v.live).symm
    · unfold still
      rw [if_neg (show x ≠ .dark from h)]
      exact l.symm
    unfold still
    rw [if_neg (show x ≠ .dark from h)]
    exact (Bool.eq_false_iff.mpr l).symm
  exact iff_of_eq (congrArg (· = true) (same _ _ _))

#print axioms gateEq
#print axioms remain
end Cohorts
end Seam.PhysicalSum.Bands
namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts
variable {g : H → Status} {r : H → Run}


open PhysicalRanks

def line (v : Status) (u b : ℕ) (W : Run → ℚ) :=
  ∑ r ∈ (Paired.menu v u b).toFinset,
    C8 (W r) * tagD8^(if still v r then 1 else 0 : ℕ)

def evaluateLine (F : ℕ → ℚ) := History2754.finish (fun _ i _ => F i)

theorem oneEvaluate (F : ℕ → ℚ) (x : ℚ) (i : ℕ) :
    evaluateLine F (C8 x * tagD8^i) = x * F i := by
  simpa only [evaluateLine,pow_zero,mul_one,one_mul,mul_comm] using
    History2754.evaluate (fun _ j _ => F j) x 0 i 0

theorem evaluateProduct (g : H → Status) (u b : ℕ) (W : H → Run → ℚ) (F : ℕ → ℚ) :
    (∑ r ∈ Wide.available u b g,(∏ j,W j (r j))*F (live (moved b g r)).card) =
      evaluateLine F (∏ j,line (g j) u b (W j)) := by
  unfold line Wide.available
  rw [prod_univ_sum,map_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [prod_mul_distrib,←map_prod,prod_pow_eq_pow_sum,←sum_filter,sum_const,
    smul_eq_mul,mul_one,oneEvaluate,remain]

#print axioms evaluateProduct
end Cohorts
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
