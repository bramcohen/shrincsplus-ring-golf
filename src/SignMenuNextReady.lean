import SignOwnerNextFrames
import SignMenuAfterPair

/-! Carry the unused subtree and the first list's new end through
comparison, the optional insertion, and selection of the next child. -/

namespace Alias29.U2752.Signer.Scan.Stores.Owner
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open WordMem
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1800000

open TopSeek (word)
variable {s t : MachineState} {h : Height} {q : Hash}

structure NextReady (h : Height) (s : MachineState) : Prop extends Waiting h s where
  first : word s (atByte h.firstFrame) 0 = atByte h.firstList
  firstEnd : word s (atByte h.firstFrame) 4 = atByte (h.firstList+32)
  ports : Cached.Ports s
  radix : s.getReg .x27 = 131

theorem RightReturn.nextReady (out : RightReturn h s t) (a : Waiting h t)
    (ports : Cached.Ports t) : NextReady h t := by
  refine ⟨a,?_,?_,ports,out.radix⟩
  · apply BitVec.eq_of_toNat_eq
    rw [word_read h.leftSpan.1,Nat.add_zero,out.first]; cases h <;> rfl
  · apply BitVec.eq_of_toNat_eq
    rw [word_read h.leftSpan.1,out.firstEnd]; cases h <;> rfl

def FutureCell (h : Height) (x : Word) :=
  h.parentPtr.toNat < x.toNat ∧ x.toNat < 0x103000 ∧ x ≠ h.parentPtr+24

theorem NextReady.move (a : NextReady h s)
    (regs : ∀ r : Reg, r ∈ [.x2,.x5,.x10,.x11,.x12,.x27] → t.getReg r = s.getReg r)
    (mem : ∀ x, FutureCell h x → t.getMem x = s.getMem x) : NextReady h t := by
  refine ⟨a.toWaiting.keep (fun x hx => mem x ⟨hx.1,hx.2.1,hx.2.2.2.2⟩),?_,?_,
    ⟨(regs _ (by decide)).trans a.ports.state,(regs _ (by decide)).trans a.ports.mode,
      (regs _ (by decide)).trans a.ports.src,(regs _ (by decide)).trans a.ports.len,
      (regs _ (by decide)).trans a.ports.dst⟩,(regs _ (by decide)).trans a.radix⟩
  · rw [word,mem _ (by cases h <;> unfold FutureCell <;> decide)]; exact a.first
  · rw [word,mem _ (by cases h <;> unfold FutureCell <;> decide)]; exact a.firstEnd

theorem NextReady.walk (a : NextReady h s) (regs : RegsPreserved TopSeek.scratch s t)
    (mem : ∀ x, FutureCell h x → t.getMem x = s.getMem x) : NextReady h t := by
  apply a.move _ mem
  intro r hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> exact regs _ (by decide)

theorem NextReady.kept (a : NextReady h s) (k : TopSeek.Kept s t) : NextReady h t :=
  a.walk k.regs (fun x _ => congrFun k.mem x)

theorem NextReady.joined (a : NextReady h s) {pos : Word} (call : PairCall h q pos s)
    (out : Joined h q s t) : NextReady h t := by
  apply a.move
  · intro r hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
    rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> exact out.inserted.regs _ (by decide)
  · rintro x ⟨lo,hi,_⟩
    have bound : 0x2060 ≤ h.parentPtr.toNat ∧ 0x103000 ≤ h.parentRecord.toNat := by
      cases h <;> decide
    exact out.inserted.mem _ (.inr (by omega)) (by rw [call.frame]; intro e; rw [e] at lo; omega)
      (by rw [out.dst]; omega) (by intro i hi; omega)

end Alias29.U2752.Signer.Scan.Stores.Owner

namespace Alias29.U2752.Signer.Scan.Attached.Route
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752 Uniform2752.GiveUp
open Uniform2752.Digest (Place Mark)
open Alias29.Contest Alias29.SignRetry
open PaidSign (Piece)
open Stores
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000
attribute [local irreducible] SaltWire.index SaltWire.hide RingRows.price

variable {A : Word → Prop} {old decoded s t v u w : MachineState} {p : Place} {n b : Nat}
  {entry : MachineState} {q : Hash} {a : BitVec 256} {mark : Mark}
  {P : Projection} {st : St} {budget : Layer → Nat}

theorem Second.nextReady (r : Second A old decoded p n b q s v t) :
    Owner.NextReady (height p) t := by
  obtain ⟨z,y,k,first,_,visit,right,back⟩ := r.trace
  obtain ⟨x,l,_,keep,enter,left⟩ := first.trace
  have a := first.search.installed.waiting.keep (t := x) (fun x _ => congrFun keep.mem x)
  have b := a.menu enter.entry left (.inl rfl)
  have d := b.keep (t := y) (fun x hx => visit.mem _ hx.2.2.2.2)
  exact back.nextReady (d.menu visit.entry right (.inr rfl)) right.ports

theorem Comparison.nextReady (c : Comparison A old decoded p n b q s v t) :
    Owner.NextReady (height p) t := by
  obtain ⟨_,second,_,comp,_⟩ := c.trace
  exact second.nextReady.walk comp.regs (fun _ hx => comp.mem _ hx.2.2)

theorem FirstPair.nextReady (r : FirstPair A old decoded p n b q s v t) :
    Owner.NextReady (height p) t := by
  rcases r.outcome with ⟨c,_⟩|⟨_,_,c,call,_,_,out⟩
  · exact c.nextReady
  · exact c.nextReady.joined call out

theorem AfterPair.nextReady (r : AfterPair A old decoded p n b q s v t) :
    Owner.NextReady (height p) t := by
  obtain ⟨_,before,draw⟩ := r.previous
  apply before.nextReady.walk draw.regs
  rintro x ⟨lo,_,_⟩
  rcases draw.choice with ⟨_,_,_,_,mem⟩|⟨_,_,_,_,mem⟩
  · exact congrFun mem x
  · apply mem
    intro e
    rw [e] at lo
    have ht : ((height p).grand+24).toNat < (height p).parentPtr.toNat := by
      cases height p <;> decide
    omega

end Alias29.U2752.Signer.Scan.Attached.Route
