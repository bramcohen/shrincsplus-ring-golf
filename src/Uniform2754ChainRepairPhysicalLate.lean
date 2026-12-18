import Uniform2754ChainRepairPhysicalPools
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
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

open Wide.Repair.Hybrid
variable {g q f : ℕ} {M : Policies} {z : Lanes n} {b c : Bin n}

def later (w : Visit) : ℕ := if w.now then 0 else 1
def totalLate : List Visit → ℕ
  | [] => 0
  | w::xs => later w + totalLate xs

theorem doubleCount [Fintype I] (X : Stamps I) :
    draws false (stType X) = ∑ i,totalLate (Hybrid.stamped i X) := by
  induction X with
  | nil => simp [stType,draws,Hybrid.stamped,totalLate]
  | cons x X ih =>
    obtain ⟨v,U⟩ := x
    have e (i : I) : totalLate (Hybrid.stamped i ((v,U)::X)) =
        (if i∈U then later v else 0)+totalLate (Hybrid.stamped i X) := by
      by_cases h : i∈U <;> simp [Hybrid.stamped,h,totalLate]
    simp only [e,sum_add_distrib,←ih]
    have sum : ∑ i : I,(if i∈U then later v else 0)=U.card*later v := by
      rw [←sum_filter,show univ.filter (fun i => i∈U)=U from by ext;simp,sum_const,smul_eq_mul]
    rw [sum]
    by_cases h : v.now <;> simp [stType,draws,later,h]

theorem unitLate (y : Run) (X : List Visit)
    (h : (if y≠.dark then 1 else 0) + X.length ≤ 1) :
    totalLate X + takeBit (view y X=.early) = takeBit ((view y X).tags=true) := by
  cases X with
  | nil =>
    unfold view
    split_ifs <;> rfl
  | cons v xs =>
    have z : y=.dark := by by_contra ne;simp [ne] at h
    simp only [List.length_cons] at h
    have l : xs=[] := List.length_eq_zero_iff.mp (by omega)
    subst xs y
    by_cases a : v.now <;> simp [view,totalLate,later,a,takeBit,Operation.tags]

theorem lateCount (ok : b.available g q f s M z) :
    draws false (stType (b.sheet g s)) + (b.Y.stat g s b.M).early =
      (b.Y.stat g s b.M).marks := by
  rw [doubleCount]
  dsimp only [Body.stat,summarize]
  rw [←sum_add_distrib]
  refine sum_congr rfl ?_
  intro i _
  have h := oneVisit ok i
  simp only [Bin.sheet,splitRead,Body.sheet,stamped_eq,Hybrid.cell,participants,mem_filter,
    mem_univ,true_and] at h ⊢
  exact unitLate (b.Y.run i) _ h
#print axioms lateCount
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

