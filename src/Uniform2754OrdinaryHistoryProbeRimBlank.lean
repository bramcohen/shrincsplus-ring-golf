import Uniform2754OrdinaryHistoryProbeRimFree
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Rim
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.Tree
variable {a w : Path} {x y : Site} {n t i j : ℕ}

local instance rcEndProbe : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {S R : Finset Probe} {U : Span} {X : Leaves}

variable {u : StampKey w}

variable {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {P Q : Finset Probe}

def blankCols (w : Path) (u : StampKey w) (Q : Finset Probe) :=
  (univ : Finset PhysicalRanks.Column).filter fun c =>
    ∀ q ∈ Q, ¬ atGuard ranks w u c q

theorem blankEq (tot : ∑ j,v j=1) (lo : 44 ≤ stamp u) :
    localFee v ranks u Q = 1 - ((blankCols ranks w u Q).card : ℚ)/1020 := by
  have far : 8-u.val.1.val=0 := by unfold stamp at lo;omega
  rw [localFee,Fintype.sum_prod_type]
  simp only [localTest,if_neg (not_lt.mpr lo),far,pow_zero,one_mul,
    sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero,one_smul]
  have eq (c : PhysicalRanks.Column) :
      (∑ j, if ∀ q ∈ Q, ¬ atGuard ranks w u c q then (0:ℚ) else v j/1020) =
      1/1020 - (if ∀ q ∈ Q, ¬ atGuard ranks w u c q then 1/1020 else (0:ℚ)) := by
    by_cases m : ∀ q ∈ Q, ¬ atGuard ranks w u c q
    · simp only [if_pos m,sum_const_zero,sub_self]
    simp only [if_neg m,←sum_div,tot,sub_zero]
  simp_rw [eq]
  rw [sum_sub_distrib,←sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    card_univ,PhysicalRanks.cardColumn,blankCols]
  push_cast
  ring
#print axioms blankEq
def available (U : Span) (u : StampKey w) (Q : Finset Probe) :=
  if flagged U (w.site 44) (stamp u-44) (pt u) then 0 else (blankCols ranks w u Q).card

def five (w : Path) (U : Span) (Q : Finset Probe) :=
  (∑ j : Fin 2,available ranks U (spot (t:=44) (n:=0) w (by decide) (by decide) j) Q) +
  (∑ j : Fin 3,available ranks U (spot (t:=44) (n:=1) w (by decide) (by decide) j) Q)

theorem guardPanel (tot : ∑ j,v j=1) (w : Path) (U : Span) (Q : Finset Probe) :
    compute v ranks w Q U 44 [] = 5-(five ranks w U Q:ℚ)/1020 := by
  have p : (∑ u ∈ activeAt w 44,(available ranks U u Q:ℚ))=(five ranks w U Q:ℚ) := by
    rw [sumGuard,five,Nat.cast_add,Nat.cast_sum,Nat.cast_sum]
  have k : (∑ _u ∈ activeAt w 44,(1:ℚ)) = 5 := by
    rw [sumGuard]
    simp only [sum_const,card_univ,Fintype.card_fin]
    norm_num
  rw [compute,←p,←k,sum_div,←sum_sub_distrib]
  apply sum_congr rfl
  intro u hu
  rw [localBill,available,blankEq v ranks tot (liveMark.mp hu).1]
  split <;> simp
#print axioms guardPanel
end Rim
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
