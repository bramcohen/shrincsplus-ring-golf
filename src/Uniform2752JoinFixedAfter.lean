import Uniform2752JoinDebit

/-! At the active producer the END, STEP and CUR fields may change.
Recover its fixed header from the local write contract. -/

namespace Alias29.U2752.JoinSweep
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch.Next (Layout)
open TopBatch (read w small Valid)
open Signer.Scan.Attached.Route.LowerCall.Tip.JoinTip (Metadata)
open Uniform2752.JoinPackets (Producer)
open JoinBand (Band)
open Signer.Scan.Attached (Layer)
open LowerFrames (base count count_le capacity list_span)
open TopSeek (stateAddr)
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 17000

variable {a : Layer} {i j n : Nat} {s t : MachineState} {head x : Word} {p : Producer}

theorem Patch.local_read (h : Patch a i s t) (hi : i < count a) {n : Nat}
    (al : n%4 = 0) (ok : (8 ≤ n ∧ n ≤ 20) ∨ (32 ≤ n ∧ n ≤ 60)) :
    read t (base i+n) = read s (base i+n) := by
  have := count_le a
  have lo : 0xc0000 ≤ start a i := (list_span hi.le).1
  apply h.keep
  · constructor <;> unfold base <;> omega
  all_goals unfold base;omega

theorem Patch.local_header (h : Patch a i s t) (hi : i < count a) :
    t.getMem (w (base i+32)) = s.getMem (w (base i+32)) := by
  have := count_le a
  have lo : 0xc0000 ≤ start a i := (list_span hi.le).1
  have addr : (w (base i+32)).toNat = base i+32 := small (by unfold base;omega)
  have same : Band s t (base i+32) (base i+64) := by
    intro z l r v
    exact h.keep z v (by unfold base at *;omega) (.inr (.inr l)) (.inl (by unfold base at *;omega))
  exact same.word (by unfold base;omega) _ (by rw [addr];unfold base;omega)
    (by rw [addr]) (by rw [addr];omega)

theorem first_same (hi : i < count a) (frame : s.getReg .x4 = w (base i))
    (reg : t.getReg .x4 = s.getReg .x4) (eq : TopHash.start t = TopHash.start s) :
    read t (base i) = read s (base i) := by
  have := count_le a
  have addr : (s.getReg .x4).toNat = base i := by rw [frame,small (by unfold base;omega)]
  have al : (s.getReg .x4).toNat%8 = 0 := by rw [addr];unfold base;omega
  have val := congrArg BitVec.toNat eq
  simp only [TopHash.start,reg,BitVec.zeroExtend,BitVec.toNat_setWidth_of_le (show 32 ≤ 64 by decide),
    ← JoinBand.low t _ al,← JoinBand.low s _ al,addr] at val
  exact val

theorem Fixed.after_row (f : Fixed s a i head) (hi : i < count a)
    (frame : s.getReg .x4 = w (base i)) (st : JoinPick.Stable s t (start a i) (capacity a i)) :
    Fixed t a i head := by
  have h := Patch.of_stable hi frame st
  refine ⟨(first_same hi frame st.frame st.base).trans f.first,?_,?_,?_,
    (h.label hi (j := i/2) (by omega)).trans f.label,(h.local_header hi).trans f.header,?_,?_,?_⟩
  all_goals rw [h.local_read hi (by decide) (by decide)]
  all_goals
    first
    | exact f.limit
    | exact f.kids
    | exact f.parent
    | exact f.out
    | exact f.used
    | exact f.stop

#print axioms Fixed.after_row
end Alias29.U2752.JoinSweep
