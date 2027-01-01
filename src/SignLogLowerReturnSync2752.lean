import SignLogLowerReturnCallback2752

/-! Equal offer inputs force the same return case, including the refusal
epilogue. A resumed pair keeps the side words for the next search. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent link Safe Again slots kept)
open Stores.UpperOffer (regs count query Children)
open Stores.UpperOffer.Callback (Completed Back Veto status drawn refusals)
open Alias29.U2752.LogHeap.Logical (Side status_eq offer_sync)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

variable {l : Layer} {s t u v : MachineState} {h : Hash} {a : BitVec 256}

theorem noFourBack (c : Completed (parent l) s t a)
    (ne : status (parent l) s a ≠ 4) (back : Back (parent l) t 4) : False := by
  cases c.exit with
  | stop four _ => exact ne four
  | last _ _ b | veto _ _ b => exact absurd (back.2.symm.trans b.2) (by decide)
  | resume _ _ r => exact absurd (back.2.symm.trans r.src) (by decide)
  | select _ _ b _ => exact absurd (back.2.symm.trans b.2) (by decide)

theorem nextSide (sd : Side l s u) (q : query (parent l) s = query (parent l) u)
    (c : Completed (parent l) s t (h (query (parent l) s)))
    (d : Completed (parent l) u v (h (query (parent l) u))) : Side l t v := by
  have digit : Safe (parent l).offset := by cases l <;> unfold Safe <;> decide
  have tree : Safe 4320 := by unfold Safe; decide
  have target : Safe 0x18f0 := by unfold Safe; decide
  refine ⟨((kept c) _ digit).trans (sd.digit.trans ((kept d) _ digit).symm),?_,
    ((kept c) _ target).trans (sd.target.trans ((kept d) _ target).symm),?_,?_⟩
  · rw [kept c _ tree,kept d _ tree]
    exact sd.parent
  · rw [c.pad,d.pad,q]
    simp only [refusals,drawn,sd.target,sd.pad]
  · rw [c.debit,d.debit,sd.count]

theorem debitOne (c : Completed (parent l) s t a) (more : count s ≠ 0) :
    slots t + 1 = slots s := by
  have le : 1 ≤ slots s := by
    apply Nat.pos_of_ne_zero
    intro e
    exact more (BitVec.eq_of_toNat_eq e)
  unfold slots at le ⊢
  rw [c.debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ count s from le),
    show (1 : BitVec 32).toNat = 1 from rfl]
  omega

def CallbackPair (h : Hash) (l : Layer) (s t u v : MachineState) : Prop :=
  (t.pc = resultPC l ∧ t.getReg .x10 = 0 ∧ t.getReg .x2 = 0x18d0 ∧
    v.pc = resultPC l ∧ v.getReg .x10 = 0 ∧ v.getReg .x2 = 0x18d0) ∨
  (Again h l s t ∧ Again h l u v ∧ Side l t v ∧ slots t + 1 = slots s) ∨
  (Completed (parent l) s t (h (query (parent l) s)) ∧
    Completed (parent l) u v (h (query (parent l) u)) ∧
    Back (parent l) t 1 ∧ Back (parent l) v 1 ∧ ¬ Veto s ∧
    Children s (regs s) t ∧ Children u (regs u) v)

theorem sameCallback (sd : Side l s u) (q : query (parent l) s = query (parent l) u)
    (veto : Veto s ↔ Veto u) (ps : s.pc = (parent l).base) (pu : u.pc = (parent l).base)
    (more : count s ≠ 0)
    (left : CallbackResult l s t (h (query (parent l) s)))
    (right : CallbackResult l u v (h (query (parent l) u))) :
    CallbackPair h l s t u v := by
  have eq : status (parent l) s (h (query (parent l) s)) =
      status (parent l) u (h (query (parent l) u)) := by
    rw [q,status_eq sd]
  rcases left with ⟨four,pt,zt,bt⟩ | ⟨ne,c⟩
  · rcases right with ⟨_,pv,zv,bv⟩ | ⟨ne',_⟩
    · exact .inl ⟨pt,zt,bt,pv,zv,bv⟩
    · exact (ne' (eq.symm.trans four)).elim
  rcases right with ⟨four,_⟩ | ⟨_,d⟩
  · exact (ne (eq.trans four)).elim
  rcases offer_sync h c d q sd veto with ⟨b,_⟩ | ⟨b,b'⟩ | ⟨r,r',pos⟩ | ⟨b,b',good,k,k'⟩
  · exact (noFourBack c ne b).elim
  · exact .inl ⟨b.1.trans (link l),b.2,c.base,b'.1.trans (link l),b'.2,d.base⟩
  · have mt : count t ≠ 0 := by rw [c.debit]; exact pos
    have mv : count v ≠ 0 := by rw [d.debit,← sd.count]; exact pos
    exact .inr (.inl ⟨⟨c,r,mt,ps⟩,⟨d,r',mv,pu⟩,nextSide sd q c d,debitOne c more⟩)
  · exact .inr (.inr ⟨c,d,b,b',good,k,k'⟩)

#print axioms noFourBack
#print axioms nextSide
#print axioms debitOne
#print axioms sameCallback
end Alias29.U2752.SignerLog.Scan.Offers
