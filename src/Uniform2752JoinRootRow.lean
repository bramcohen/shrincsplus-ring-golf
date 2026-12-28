import Uniform2752JoinLazyOpen
import Uniform2752JoinAvailable
import Uniform2752JoinRearm

/-! A mode-zero root row advances STEP on a miss. A hit returns
the selected pointers and saves the suffix for a callback retry. -/

namespace Alias29.U2752.JoinPick
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinPartner (entry)
open JoinRecover (Child PairAt)
open JoinLoop (fieldNat Updated)
open TopSeek (field loc draw other)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 18000

def RootCursor (l r : Child) (m a cur : Nat) (out : List Pair) :=
  Uniform2752.JoinState.Frame (test l r m) l.first.length r.first.length (out.length+1)
    a cur (partner l r a) out

def RootExit (b : Word) (s t : MachineState) (l r : Child) (m a : Nat) (out : List Pair) :=
  (t.pc = b ∧ Updated s t (a+1) 0 ∧ RootCursor l r m (a+1) 0 out) ∨
  ∃ cur p, cur ≠ 0 ∧ t.pc = loc b (LowerSeek.matchedIndex b) ∧ Updated s t a cur ∧
    PairAt l r (body l r p) (t.getReg .x17) (t.getReg .x18) ∧
    RootCursor l r m a cur (out ++ [p])

variable {s : MachineState} {l r : Child} {m : Nat} {b : Word} {out : List Pair}

theorem root_row (site : LowerSeek.Site b) (span : TopSeek.Span (s.getReg .x4) 64)
    (mode : s.getReg .x7 = 0)
    (left : Available s (field s 16) l m ((fieldNat s 0+2)/2))
    (right : Available s (field s 16+64) r m ((fieldNat s 0+1)/2))
    (h : Have b s (test l r m) l.first.length r.first.length (out.length+1) out) :
    ∃ t cycles, Steps Signer.image s cycles cycles t ∧ RootExit b s t l r m (fieldNat s 0) out := by
  have := left.size
  have := left.data.high
  have fit : fieldNat s 0+1 < 2^32 := by omega
  obtain ⟨geo,dx,py⟩ := lazy_geometry left right mode (by omega)
  have keep : TopSeek.Kept s s := ⟨fun _ _ => rfl,rfl⟩
  have fields := geo.fields keep h.drawn h.sibling h.step h.bit
  have base : (TopSeek.startAt s .x8).toNat = partner l r (fieldNat s 0) := by
    rw [TopSeek.startAt,h.sibling];exact py
  have row := served_row left.data right.data fields
    (by rw [TopSeek.startAt,h.drawn];exact dx) base
  obtain ⟨t,c,k,n,path,_,_,res⟩ := row.go site h.pc span
    (by rw [h.sibling];exact geo.partner) (by rw [h.drawn];exact geo.draw) rfl fit
    h.pending (Nat.lt_succ_self _)
  refine ⟨t,c,path,?_⟩
  rcases res with ⟨pc,w,all⟩ | ⟨i,_,pc,w,pair,st⟩
  · have st := all (partner l r (fieldNat s 0+1))
    unfold JoinContinue.Stored at st
    rw [w.step,w.cur] at st
    exact .inl ⟨pc,w,st⟩
  · unfold JoinContinue.Stored at st
    rw [base] at w st
    rw [w.step,w.cur] at st
    exact .inr ⟨_,_,by omega,pc,w,pair,st.rearm⟩

#print axioms root_row
end
end Alias29.U2752.JoinPick
