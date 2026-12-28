import Uniform2752JoinSiblingAddr
import Uniform2752JoinLazyOpen

/-! On a successful child return, recover the actual parent frame,
drawn address, sibling address and pending row from the heap fields. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (base lists count count_le list_step list_span capacity seekPC)
open JoinPick (Control)
open Uniform2752.JoinLabel (divisor)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (read_word)
open TopBatch (read w small)
open LowerFrames (modulus cap_pos)
open TopBatch.Next (Layout)
open JoinRecover (Child)
open TopSeek (Span field loc)
open Uniform2752.JoinReuse (Pair)
open Uniform2752.JoinState (Frame)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 20000

variable {s : MachineState} {j a nx ny cap p : Nat} {b : Word}
  {ok : Pair → Bool} {out : List Pair}

theorem heap_span (hi : j < 1984) : Span (w (base j)) 64 := by
  rw [Span,small (by unfold base;omega)]
  change _ ∧ base j+64 ≤ 2^24
  unfold base
  omega

theorem heap_field (reg : s.getReg .x4 = w (base j)) (hi : j < 1984) (n : Nat) :
    (field s n).toNat = read s (base j+n) := by
  rw [field,reg,← read_word s _ (heap_span hi).1,small (by unfold base;omega)]

theorem lazy_return (site : LowerSeek.Site b) (pc : s.pc = loc b 18)
    (hi : 2*j+1 < 1984) (draw : s.getReg .x4 = w (base (requestIndex j a)))
    (par : read s (base (requestIndex j a)+20) = base j)
    (kids : read s (base j+16) = base (2*j)) (step : read s (base j+24) = a)
    (st : Frame ok nx ny cap a 0 p out)
    (left : (a+2)/2 ≤ nx) (right : (a+1)/2 ≤ ny) :
    ∃ t, Steps Signer.image s 6 6 t ∧ TopSeek.Kept s t ∧
      t.getReg .x4 = w (base j) ∧ JoinPick.Have b t ok nx ny cap out := by
  have d : requestIndex j a < 1984 := by unfold requestIndex;omega
  have e : otherIndex j a < 1984 := by unfold otherIndex;omega
  have parent : field s 20 = w (base j) := by
    apply BitVec.eq_of_toNat_eq
    rw [heap_field draw d,par,small (by unfold base;omega)]
  have span := heap_span (j := j) (by omega)
  have ix : (TopSeek.word s (field s 20) 24).toNat = a := by
    rw [parent,← read_word s _ span.1,small (by unfold base;omega),step]
  obtain ⟨t,path,here,keep,frame,dx,py,index,bit,row⟩ := JoinContinue.lazy_start site pc
    (by rw [draw];exact heap_span d) (by rw [parent];exact span)
    (by rw [draw,xor_frame hi];exact heap_span e) st left right ix
  have reg := frame.trans parent
  have same (off : Nat) : (field t off).toNat = read s (base j+off) := by
    have addr : (w (base j)).toNat = base j := small (by unfold base;omega)
    have eq := read_word s (w (base j)) span.1 off
    rw [addr] at eq
    rw [eq,field,reg]
    simp only [TopSeek.word,MachineState.getMem,keep.mem]
  have child : field t 16 = w (base (2*j)) := by
    apply BitVec.eq_of_toNat_eq
    rw [same,kids,small (by unfold base;omega)]
  have pos : JoinLoop.fieldNat t 0 = a := by rw [← JoinPick.step_eq,same,step]
  obtain ⟨x,y⟩ := pick_frames child pos
  refine ⟨t,path,keep,reg,here,?_,?_,index.trans pos.symm,bit,?_⟩
  · rw [dx,draw,x]
  · rw [py,draw,xor_frame hi,y]
  · rw [pos];exact row

#print axioms lazy_return
end
end Alias29.U2752.JoinSweep
