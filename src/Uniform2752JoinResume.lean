import Uniform2752JoinGeometry

/-! Combine the saved-cursor and fresh-draw modes at seek. The first
list ends exactly at the cap or after the last completed draw. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinReuse (Pair)
open JoinContinue (Stored AtRow)
open JoinLoop (fieldNat)
open TopSeek
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 17000

variable {s t : MachineState} {b : Word} {nx ny cap : Nat} {out : List Pair}
  {ok : Pair → Bool}

def Pending (b : Word) (s t : MachineState) (ok : Pair → Bool)
    (nx ny cap : Nat) (out : List Pair) :=
  (t.pc = loc b (LowerSeek.fullIndex b) ∧ out = Uniform2752.JoinReuse.first ok nx ny cap) ∨
  (t.pc = loc b 24 ∧ out.length < cap ∧
    t.getReg .x9 = draw s ∧ t.getReg .x8 = other s ∧
    JoinRange.Fields t nx ny (fieldNat s 0) ∧ AtRow t ok nx ny cap (fieldNat s 0) out)

theorem resume (site : LowerSeek.Site b) (pc : s.pc = b) (span : Span (s.getReg .x4) 64)
    (nr : root s = false) (node : tip s = false)
    (size : out.length ≤ cap) (stop : full s = true ↔ out.length = cap)
    (st : Stored s ok nx ny cap (TopSeek.first s (other s)).toNat out)
    (mode : batch s = true)
    (geo : Geometry s (draw s) (other s) nx ny (fieldNat s 0)) :
    ∃ t cost, Steps Signer.image s cost cost t ∧ Kept s t ∧ t.getReg .x4 = s.getReg .x4 ∧
      Pending b s t ok nx ny cap out := by
  obtain ⟨t,c,path,keep,res⟩ := dispatch site pc span nr node size stop st
  rcases res with ⟨here,reg,done⟩ | ⟨v,k,reg,ch,room,cases'⟩
  · exact ⟨t,_,path,keep,reg,.inl ⟨here,done⟩⟩
  obtain ⟨drawn,partner,step,bit⟩ := child_regs k reg ch
  have fields := geo.fields keep drawn partner step bit
  rcases cases' with ⟨here,frame,row⟩ | ⟨empty,⟨_,here,frame⟩ | ⟨lazyMode,_⟩⟩
  · exact ⟨t,_,path,keep,frame,.inr ⟨here,room,drawn,partner,fields,row⟩⟩
  · have saved : Stored t ok nx ny cap (TopSeek.first s (other s)).toNat out := by
      unfold Stored
      rw [kept_field keep frame,kept_field keep frame]
      exact st
    have active : batch t = true := by rw [batch,keep.regs .x7 (by decide)];exact mode
    obtain ⟨u,n,go,_,row,which⟩ := JoinContinue.batch_start site here
      (by rw [partner];exact geo.partner) (by rw [drawn];exact geo.draw) fields active saved
      (kept_field keep frame 0) ((kept_field keep frame 1).trans empty)
    refine ⟨u,_,path.trans go,keep.trans row.toKept,row.frame.trans frame,?_⟩
    rcases which with done | ⟨next,range,atRow⟩
    · exact .inl done
    · exact .inr ⟨next,room,row.draw.trans drawn,row.other.trans partner,range,atRow⟩
  · simp [mode] at lazyMode

#print axioms resume
end Alias29.U2752.JoinPick
