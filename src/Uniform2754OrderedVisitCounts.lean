import Uniform2754OrderedRowCounts
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace Coins.Account.SlotPrice
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {n : ℕ}


open Colors CarrierFinite

open Rolling CarrierAccept
variable {s r : ℕ} {a : Fin 4}
variable {g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census}
    {σ : CarrierAccept.Shape} {t : Colors.Strip}

variable {R A D : Finset (Fin n)} {k b l h j fuel : ℕ} {P : Policy}


def Group.size (v : Group) := v.marked+v.plain

theorem occurrences (R : Finset (Fin n)) (X : Stamps (Fin n)) :
    (((X.map (summarizeStamp R)).map Group.marked).sum =
      ∑ i∈R,(Hybrid.stamped i X).length) ∧
    (((X.map (summarizeStamp R)).map Group.size).sum =
      ∑ i,(Hybrid.stamped i X).length) := by
  induction X with
  | nil => simp [Hybrid.stamped]
  | cons x X ih =>
    obtain ⟨v,U⟩ := x
    have expand (i : Fin n) : (Hybrid.stamped i ((v,U)::X)).length =
        (if i∈U then 1 else 0)+(Hybrid.stamped i X).length := by
      by_cases h : i∈U <;> simp [Hybrid.stamped,h,Nat.add_comm]
    have count (S : Finset (Fin n)) : (∑ i∈S,if i∈U then 1 else 0) = (U∩S).card := by
      rw [←sum_filter,show S.filter (fun i => i∈U) = U∩S by ext;simp [and_comm]]
      simp
    have size : (summarizeStamp R (v,U)).size=U.card := by
      unfold Group.size summarizeStamp
      exact (Nat.add_comm _ _).trans (card_sdiff_add_card_inter U R)
    simp only [List.map_cons,List.sum_cons,expand,sum_add_distrib,count,inter_univ,
      ih.1,ih.2,size]
    exact ⟨rfl,True.intro⟩

theorem unitCount (y : Run) (X : List Visit)
    (h : (if y≠.dark then 1 else 0) + X.length ≤ 1) :
    X.length = takeBit ((view y X).tags=true) := by
  cases X with
  | nil => unfold view; split_ifs <;> rfl
  | cons v xs =>
    have z : y=.dark := by by_contra ne; simp [ne] at h
    simp only [List.length_cons] at h
    have emp : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs y
    by_cases a : v.now <;> simp [view,a,takeBit,Operation.tags]

#print axioms occurrences
#print axioms unitCount
end Coins.Account.SlotPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
