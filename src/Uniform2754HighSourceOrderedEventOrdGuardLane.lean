import Uniform2754HighSourceOrderedEventOrdGuardCut
import Uniform2754HighSourceOrderedEventOrdGuardCounts

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace EndPrice
open _root_.Short2755.Primary.RootGame.Alias29.PhysicalRanks (rankEquiv)
open _root_.Short2755.Primary.RootGame.Alias29.FastPairs (cell extCount)

def lane (w : GuardWord) (J : Atoms) (d e : Bool) : ℕ :=
  cell w.a w.b w.c (cut J d e).index

theorem lane_count (w : GuardWord) (J : Atoms) (d e : Bool) :
    (∑ i : Fin 255, if Disjoint (digitsSet (lastOf i) w d e) J then 1 else 0) =
      lane w J d e := by
  rw [lane,extCount,←Equiv.sum_comp rankEquiv]
  apply sum_congr rfl
  intro i _
  simp only [disjoint_digits,lastOf,Equiv.symm_apply_apply]

def compCount (w : GuardWord) (J : Atoms) :=
  lane w J true true + lane w J true false +
    (lane w J false true + lane w J false false)

def arrivalCount (w : GuardWord) (J : Atoms) :=
  lane w (J.erase 2) false true + lane w (J.erase 2) false false

theorem compCount_eq (w : GuardWord) (J : Atoms) :
    avoids (compDigits w) J = compCount w J := by
  unfold avoids compCount
  rw [Finset.card_filter]
  simp only [LastDraw,Fintype.sum_prod_type,Fintype.sum_bool,compDigits]
  simp only [←lane_count]
  apply congrArg₂ (· + ·) <;> apply congrArg₂ (· + ·) <;> apply sum_congr rfl <;>
    intro i _ <;> exact if_congr Iff.rfl rfl rfl

theorem arrivalCount_eq (w : GuardWord) (J : Atoms) :
    avoids (arriveDigits w) J = arrivalCount w J := by
  have he : ∀ S : Atoms, Disjoint (S.erase 2) J ↔ Disjoint S (J.erase 2) := by
    intro S
    simp only [disjoint_left,mem_erase]
    grind
  unfold avoids arrivalCount
  rw [Finset.card_filter]
  simp only [Residual,Fintype.sum_prod_type,Fintype.sum_bool,arriveDigits,he,lane_count]

#print axioms compCount_eq
#print axioms arrivalCount_eq
end EndPrice
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
