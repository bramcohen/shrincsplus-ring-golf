import Uniform2752JoinRowSeek

/-! One physical request either reaches full, returns one slot, or
increases STEP while leaving the output length unchanged. -/

namespace Alias29.U2752.JoinSweep.Physical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base addr lists count count_le list_span capacity modulus Fields)
open TopBatch (w read small)
open Uniform2752.JoinHeap Uniform2752.JoinProducer
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (layer)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 19000


variable {l : Layer} {s t : MachineState} {j i n : Nat}

open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Focus AnyAdded)
open JoinPick (changes)

open Signer.Scan.Attached.Route.LowerCall.Physical (Graph Point bump)
open Signer.Scan.Attached.Route.LowerCall.Tip (blocks)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Same step_any)
open LowerFrames (seekPC)
open Signer.Scan.RingRows (Run)
open TopSeek (loc)

open Signer.Scan.Attached.Route.LowerCall (Again)
open JoinBand (Band)
open JoinLoop (Updated fieldNat)
variable {q : Hash} {u : MachineState} {m a p : Nat}

theorem request_once (lo : 2 ≤ i) (hi : i < count l) (children : Children l q i)
    (st : State l s) (mode : Lazy l s) (pc : AtSeek s l i) :
    ∃ t n, Path l q i s t n ∧ (Reply l i s t ∨ Retry l i s t) := by
  have := count_le l
  have row := st.rows i lo hi
  have focus : Focus s i := ⟨pc.2,mode.root,mode.ports⟩
  by_cases full : TopSeek.full s = true
  · have ne : TopSeek.root s = false := by
      apply beq_eq_false_iff_ne.mpr
      intro eq
      have pos := focus.address hi
      rw [eq,mode.root] at pos
      change 0x92040 = base i at pos
      unfold base at pos
      omega
    obtain ⟨t,path,here,_,keep⟩ := (LowerFrames.site l).seek pc.1
      (by rw [pc.2];exact heap_span (by omega))
    rw [LowerSeek.seekPC,ne,if_neg (by decide),if_pos full] at here
    exact ⟨t,0,.quiet st path keep,.inl (.inl here)⟩
  have room : delivered s l i < capacity l i :=
    lt_of_le_of_ne row.size (fun eq => full ((row.at_capacity hi pc).mpr eq))
  by_cases tip : count l/2 ≤ i
  · obtain ⟨t,run,out⟩ := st.tip q lo hi focus room pc.1 mode.mode tip
    exact ⟨t,_,out.path hi run (if_pos tip).symm,
      .inl (.inr ⟨out.pc,out.write.frame.trans pc.2,out.appended.added⟩)⟩
  have kids : 2*i+1 < count l := by omega
  have fam : Family l i s := ⟨by omega,kids,pc.2,row.kids.trans (if_pos (by omega))⟩
  have go : Enabled s := .inr ⟨Bool.eq_false_iff.mpr full,
    Bool.eq_false_iff.mpr (fun e => tip ((row.is_tip hi pc).mp e))⟩
  obtain ⟨t,n,path,exit|retry|⟨found,same⟩⟩ := fam.advance st mode children pc.1 go
  · exact ⟨t,n,path,.inl (.inl exit)⟩
  · exact ⟨t,n,path,.inr retry⟩
  have next := mode.later path.regs
  obtain ⟨u,run,out⟩ := path.state.internal q lo kids ⟨found.frame,next.root,next.ports⟩
    (by rw [same];exact room) found.pc next.mode found.left found.right
  exact ⟨u,_,path.trans (out.path hi run (if_neg tip).symm),.inl (.inr
    ⟨out.pc,out.write.frame.trans found.frame,by rw [out.appended.added,same]⟩)⟩

theorem serve_from_children (lo : 2 ≤ i) (hi : i < count l) (children : Children l q i) :
    Serve l q i := by
  intro s st mode pc
  have bound : stepAt s i < 2^32 := (s.getWord32 (w (base i+24))).isLt
  generalize eq : 2^32-stepAt s i = fuel
  induction fuel generalizing s with
  | zero => omega
  | succ k ih =>
    obtain ⟨t,n,path,exit|⟨back,len,step⟩⟩ := request_once lo hi children st mode pc
    · exact ⟨t,n,path,exit⟩
    have lim : stepAt t i < 2^32 := (t.getWord32 (w (base i+24))).isLt
    obtain ⟨u,m,rest,done⟩ := ih path.state (mode.later path.regs) back lim (by omega)
    rw [Reply,len] at done
    exact ⟨u,_,path.trans rest,done⟩

theorem serve (lo : 2 ≤ i) (hi : i < count l) : Serve l q i := by
  generalize eq : count l-i = depth
  induction depth using Nat.strong_induction_on generalizing i with
  | h depth ih =>
    apply serve_from_children lo hi
    intro j lt bound
    exact ih (count l-j) (by omega) (by omega) bound rfl

#print axioms serve
end
end Alias29.U2752.JoinSweep.Physical
