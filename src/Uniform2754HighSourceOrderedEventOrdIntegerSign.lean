import Uniform2754HighSourceOrderedEventOrdIntegerSides

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers

def signed (D : ℕ) (x : ℤ) : Sides D := ⟨x.toNat,(-x).toNat,by omega⟩

theorem signed_eq (D : ℕ) (x : ℤ) : (signed D x).value = (x:ℚ) / D := by
  have h : (x.toNat:ℤ) - ((-x).toNat:ℤ) = x := by omega
  unfold Sides.value signed
  congr 1
  exact_mod_cast h

variable {D : ℕ} (f : Fin 4 → ℕ)

def ratio (D : ℕ) (d : Fin 4) := (f d : ℚ)/D

def coeffInt (D : ℕ) (p : Phase) (S : Res) (d : Fin 4) : ℤ :=
  let a : ℤ := if p = some d then 0 else D
  if S d then (f d : ℤ)-a else a

theorem coeffInt_eq (h : 0 < D) (p : Phase) (S : Res) (d : Fin 4) :
    bitCoeff p (fun _ => false) (ratio f D) d (S d) = (coeffInt f D p S d : ℚ) / D := by
  by_cases e : p = some d <;> cases hs : S d <;>
    simp [coeffInt,bitCoeff,ratio,e,hs,sub_div,div_self (by positivity : (D:ℚ) ≠ 0)]

theorem multiplier_eq (h : 0 < D) (p : Phase) (S : Res) :
    multiplier p (fun _ => false) (ratio f D) S =
      ((∏ d, coeffInt f D p S d : ℤ) : ℚ) / (D:ℚ)^4 := by
  simp only [multiplier,coeffInt_eq f h,prod_div_distrib,prod_const,card_univ,
    Fintype.card_fin,Int.cast_prod]

#print axioms multiplier_eq
end Packed.Markers
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
