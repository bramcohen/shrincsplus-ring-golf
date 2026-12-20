import Uniform2754HighSourceOrderedEventOrdPackWalkProof
import Uniform2754HighSourceOrderedEventOrdPackTest

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Raw

def skip (k : Fin 3) (b : Fin 11) := min 4 (7-k.val-4*b.val)

def phaseCode (p : Phase) := match p with
  | none => 4
  | some d => d.val

theorem phaseCode_ne (p : Phase) (d : Fin 4) : phaseCode p ≠ d.val ↔ p ≠ some d := by
  cases p with
  | none => simp [phaseCode,show 4 ≠ d.val by omega]
  | some i => simp [phaseCode,Fin.ext_iff]

theorem skip_eq (k : Fin 3) (b : Fin 11) (d : Fin 4) :
    entry (skip k b) d.val = arrival k (4*b.val+d.val) := by
  have e : d.val < skip k b ↔ Event.width k * 2^(4*b.val+d.val) ≤ 1024 := by
    unfold Event.width skip
    rw [show (16:ℕ) = 2^4 by decide,show (1024:ℕ) = 2^10 by decide,
      ←pow_add,←pow_add,pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)]
    omega
  rw [entry,arrival,if_congr e rfl rfl]

theorem profile_of_mask (k : Fin 3) (b : Fin 11) (p : Phase) (S : Res) (s : ℕ)
    (h : ∀ d : Fin 4, marked s d.val = S d) :
    Profile k b p S (marked s) (rest (skip k b) (phaseCode p) s) (entry (skip k b)) := by
  refine ⟨h,?_,skip_eq k b⟩
  intro d
  simp only [rest,retained,skip_eq,h,phaseCode_ne]

#print axioms profile_of_mask
end Packed.Raw
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
