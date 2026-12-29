import Uniform2752MarkedRun

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
open Finset Contacts Paths Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
open _root_.Uniform2752.Spill (hits)
attribute [local irreducible] Finset.univ

variable {q : ℕ}

def centers (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 9) :=
  centralLabels (fun l => Event.path k (a l)) (Event.path k r) (4*b.val)

theorem entering_eq (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 9) :
    entering (physical k q) a r b = (centers k a r b 0).card := by
  unfold entering
  split
  · rename_i hb
    simp only [centers,centralLabels,hb,mul_zero,zero_add,physical,hits,visit,mem_filter,
      mem_univ,true_and]
  split
  · rename_i hb
    simp only [centers,centralLabels,hb,mul_one,add_zero,physical,hits,visit,mem_filter,
      mem_univ,true_and]
  have e : 8+4*(b.val-2) = 4*b.val := by omega
  simp only [centers,centralLabels,add_zero,physical,hits,boundary,e,visit,mem_filter,
    mem_univ,true_and]

theorem arrivals_eq (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 9) :
    arrivals (physical k q) a r b =
      ((range 4).biUnion fun i => centers k a r b (i+1) \ centers k a r b i).card := by
  unfold arrivals
  apply congrArg Finset.card
  ext l
  simp only [physical,hits,mem_filter,mem_univ,true_and,block_arrivals,mem_biUnion,
    arrival,mem_range,mem_sdiff,centers,centralLabels,← Nat.add_assoc]
  constructor
  · rintro ⟨i,ne,eq⟩
    exact ⟨i.val,i.isLt,eq,ne⟩
  · rintro ⟨i,hi,eq,ne⟩
    exact ⟨⟨i,hi⟩,ne,eq⟩

#print axioms arrivals_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.MiddleBand
