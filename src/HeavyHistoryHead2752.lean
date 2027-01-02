import HeavyHistoryChange2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

namespace WordTariff.Histories
open Words
attribute [local irreducible] Finset.univ
set_option maxRecDepth 16000

variable (v : Data) (k : Fin 3) (j : ℕ) (l : Timeline) (z : Fin 11)

def termsAt (i : Fin 11) := localRates (rates (exactData v) k j) j i (l i)

theorem single_term :
    single (termsAt v k j l) z = changeAt v k j l z +
      if z.val = (j+1)/4 then normal v * plain v k j l else 0 := by
  rw [single_eq]
  change (modified (exactData v) k j z (l z) +
    (if z.val = (j+1)/4 then normal v * bill (exactData v) k j z (l z) none none else 0)) *
    rest v k j l z = _
  rw [add_mul,modified_eq,ite_mul,zero_mul,mul_assoc,plain_eq]

theorem head_sum (hj : j < 36) :
    (∑ z, single (termsAt v k j l) z) =
      normal v * plain v k j l + ∑ z, changeAt v k j l z := by
  simp_rw [single_term]
  rw [sum_add_distrib,add_comm]
  congr 1
  let t : Fin 11 := ⟨(j+1)/4,by omega⟩
  have eq (z : Fin 11) : z.val = (j+1)/4 ↔ z = t := Fin.ext_iff.symm
  simp [eq]

theorem pre_eq (q : ℕ) (hj : j < 36) :
    preGuard v k q j l = initial k q (l 0).fromState *
      (normal v * plain v k j l + ∑ z, changeAt v k j l z) := by
  rw [← head_sum v k j l hj]
  change ((List.ofFn (termsAt v k j l)).foldl scalar (initial k q (l 0).fromState,0)).2 = _
  rw [scalar_eq]
  simp only [zero_mul,zero_add]

#print axioms single_term
#print axioms head_sum
#print axioms pre_eq
end WordTariff.Histories
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
