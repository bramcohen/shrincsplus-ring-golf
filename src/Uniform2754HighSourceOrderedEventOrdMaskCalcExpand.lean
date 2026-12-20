import Uniform2754HighSourceOrderedEventOrdProbeMask

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable (p : Phase) (paid : Res) (fee : Fin 4 → ℚ)

def bitPrice (i : Fin 4) (b : Bool) : ℚ :=
  if b then (if p = some i then 0 else 1) else fee i

/-- The constant and the coefficient of the unresolved indicator.
For an unpaid forbidden day with fee 1 these are 0 and 1. -/
def bitCoeff (i : Fin 4) (s : Bool) : ℚ :=
  if s then (if paid i then 0 else fee i - (if p = some i then 0 else 1))
  else if p = some i then 0 else 1

def multiplier (S : Res) := ∏ i, bitCoeff p paid fee i (S i)

theorem bit_sum (i : Fin 4) (b : Bool) :
    bitPrice p fee i (paid i || b) =
      ∑ s : Bool, bitCoeff p paid fee i s * (if s && b then (0 : ℚ) else 1) := by
  rw [Fintype.sum_bool]
  cases b <;> cases hp : paid i <;> by_cases h : p = some i <;>
    simp [bitPrice,bitCoeff,hp,h]

theorem expand_bits (m : Res) :
    (∏ i, bitPrice p fee i (paid i || m i)) =
      ∑ S : Res, through S 4 m * multiplier p paid fee S := by
  have e : univ.filter (fun i : Fin 4 => i.val < 4) = univ :=
    filter_true_of_mem fun i _ => i.isLt
  simp_rw [bit_sum]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro S _
  rw [through,e,multiplier,mul_comm,←prod_mul_distrib]
  rfl

#print axioms expand_bits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
