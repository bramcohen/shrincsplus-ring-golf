import Uniform2752LargeSweepSupport

set_option autoImplicit false
set_option maxRecDepth 12000
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
open Finset Contacts Paths Batch MiddleBand
open _root_.Alias29.Digest (Ticket)
open _root_.Uniform2752.Spill (hits)
open scoped Classical
noncomputable section
attribute [local irreducible] Finset.univ

variable {q : ℕ}

def previousCount (h : History) (b : Fin 11) : Fin 30 :=
  if hz : b.val = 0 then h.1 else (h.2 ⟨b.val-1,by omega⟩).1

def arrivalCode (k : Fin 3) (a : Bucket q) (r : Ticket) (b : Fin 11) :=
  Fin.ofNat 15 (arrivals11 (MiddleBand.physical k q) a r b)

theorem encoded_step (k : Fin 3) (a : Bucket q) (r : Ticket)
    (ok : sweepAllowed (MiddleBand.physical k q) a r) (b : Fin 11) :
    let h := encode k a r
    let c := previousCount h b
    let m := arrivalCode k a r b
    feasible b c (h.2 b).1 m ∧ exitIndex k b c (h.2 b).1 m = (h.2 b).2 := by
  obtain ⟨start,after,_,_⟩ := encode_exact k a r ok
  have hc : (previousCount (encode k a r) b).val = incoming (MiddleBand.physical k q) a r b := by
    unfold previousCount incoming
    split
    · exact start
    · exact after _
  have hm : (arrivalCode k a r b).val = arrivals11 (MiddleBand.physical k q) a r b :=
    Nat.mod_eq_of_lt (arrivals_limit ok b)
  refine ⟨physical_feasible k a r ok b _ _ _ hc (after b) hm,?_⟩
  rw [exitIndex,hc,hm,after]
  by_cases hb : b.val < 9
  · rw [if_pos hb,incoming_eq,following_eq]
    simp only [encode,dif_pos hb,MiddleBand.adjusted,entering_eq]
    rfl
  · simp only [if_neg hb,encode,dif_neg hb]

#print axioms encoded_step
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.SweepMatrix
