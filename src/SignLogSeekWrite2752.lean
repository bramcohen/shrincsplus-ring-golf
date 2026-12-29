import SignLogOpenParent2752

/-! See docs/reduction/SignLogSeekRow2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.PathWindow
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan.Attached (Layer)
open Alias29.U2752.Signer.Scan.Attached.Route.LowerCall
open LowerFrames (tipPC seekPC addr w)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2500000

open TopSeek (loc Span Kept Write Range stateAddr incWord current clipped slot rowPC rowCost)
variable {l : Layer} {s t u v : MachineState} {n k c : Nat} {h : Hash} {a : Word}

theorem seek_trace (h : Hash) (run : Steps (LogHeap.Seek.block l) s k c t) :
    Prefix image h (stop l) s t k ∧ TracePrefix h (stop l) s t k [] := by
  have clear : ∀ a : MachineState, (seekPC l).toNat ≤ a.pc.toNat →
      a.pc.toNat < (seekPC l).toNat + 4 * (LogHeap.Seek.words l).length → ¬ stop l a := by
    intro a lo hi
    have band := And.intro lo hi
    rintro (e|e|e) <;> rw [e] at band <;> cases l <;> exact absurd band (by decide)
  exact (slice_run (LogHeap.Seek.installed l) clear run).2.sound h

theorem write_before (p : Kept s t) (ptr : t.getReg .x4 = s.getReg .x4) (d : Write t u a) :
    Write s u a := by
  have eq : stateAddr t = stateAddr s := congrArg (· + 24) ptr
  refine ⟨p.regs.trans d.regs (fun _ h => h) (fun _ h => h),d.frame.trans ptr,
    eq ▸ d.stored,?_⟩
  intro x ne
  rw [d.keep _ (by rw [eq]; exact ne),MachineState.getMem,p.mem]
  rfl

theorem write_frame (d : Write s u a)
    (lo : 0x92000 ≤ (s.getReg .x4).toNat) (hi : (s.getReg .x4).toNat+64 ≤ 0xb2000) :
    LowerFrame s u := by
  have f := LowerSeek.control_of_write d lo hi
  apply LowerFrame.of_full
  intro x hx
  have := (away hx).2
  exact f.mem _ (by omega)

structure RowInput (s : MachineState) (n : Nat) : Prop where
  frame : Span (s.getReg .x4) 64
  lo : 0x92000 ≤ (s.getReg .x4).toNat
  hi : (s.getReg .x4).toNat+64 ≤ 0xb2000
  partner : Span (s.getReg .x8) 64
  drawn : Span (s.getReg .x9) 64
  active : rowPC s = 38 → Span (current s) 32 ∧ Span (s.getReg .x16) (32*n) ∧
    (clipped s).toNat = (s.getReg .x16).toNat + 32*n

def skipLabels (s : MachineState) (n : Nat) :=
  ∀ i < n, TopSeek.label s (current s) ≠ TopSeek.label s (slot s i)

def RowResult (l : Layer) (s t : MachineState) (n : Nat) : Prop :=
  ((rowPC s = 51 ∨ skipLabels s n) ∧ t.pc = seekPC l ∧ Write s t (incWord s)) ∨
  ∃ i < n, skipLabels s i ∧ TopSeek.label s (current s) = TopSeek.label s (slot s i) ∧
    t.pc = loc (seekPC l) (Tip.matched l) ∧
    Write s t (replaceWord32 (s.getMem (stateAddr s)) 1 ((slot s i+32).truncate 32)) ∧
    t.getReg .x17 = (if s.getReg .x14 != 0 then slot s i else current s) ∧
    t.getReg .x18 = (if s.getReg .x14 != 0 then current s else slot s i)

theorem row_short (s : MachineState) : rowCost s ≤ 14 := by
  unfold rowCost
  split_ifs <;> decide

theorem prior_inc (p : Kept s t) (ptr : t.getReg .x4 = s.getReg .x4)
    (step : t.getReg .x13 = s.getReg .x13) (d : Write t u (incWord t)) :
    Write s u (incWord s) := by
  have w := write_before p ptr d
  rw [incWord,stateAddr,ptr,step,MachineState.getMem,p.mem] at w
  exact w

end Alias29.U2752.SignerLog.Scan.PathWindow
