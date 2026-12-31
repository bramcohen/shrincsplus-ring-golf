import SaltReaderSplit
namespace Alias29.U2752.SaltReader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PathMemory
set_option autoImplicit false
open Alias29.Contest.SaltWire
structure Done (im : Image) (s t : MachineState) (c : Code) (r : Salt) : Prop
  extends Run im s t c where
 lo : t.getReg .x8 = BitVec.ofNat 64 r.val
 hi : t.getReg .x9 = BitVec.ofNat 64 (r.val / 2^64)
variable {im : Image} {s : MachineState} {p n q m : Nat} {z : Bytes 2752}
theorem run (hc : CodeAt im s.pc (code p n q m)) (hz : readBuffer s 80 2752 = z)
  (left : p+n ≤ 22016) (right : q+m ≤ 22016) (total : n+m = 92) :
  ∃ t, Done im s t (code p n q m) (salt z p n q m) := by
 unfold code lowCode highCode at hc ⊢
 obtain ⟨u,a⟩ := collect_run (first hc) hz (by omega) (by omega) (by omega)
 have hu := a.next hc
 let v := execInstrBr u (.ADDI .x9 .x28 0)
 have uv : Run im u v [0x000e0493] := ⟨.step (hu.fetch u rfl) rfl (.refl _), rfl, rfl⟩
 have hv := uv.next hu
 obtain ⟨w,b⟩ := collect_run (first hv) ((a.trans uv).input hz) (by omega) (by omega) (by omega)
 have hw := b.next hv
 let t := execInstrBr w (.ADDI .x8 .x28 0)
 have wt : Run im w t [0x000e0413] := ⟨.step (hw.fetch w rfl) rfl (.refl _), rfl, rfl⟩
 refine ⟨t, ⟨a.trans (uv.trans (b.trans wt)), ?_, ?_⟩⟩
 · have copy : t.getReg .x8 = w.getReg .x28 := BitVec.add_zero _
   exact copy.trans (b.value.trans (low z total))
 · have copy : v.getReg .x9 = u.getReg .x28 := BitVec.add_zero _
   exact b.hi.trans (copy.trans (a.value.trans (high z total)))
theorem initial (kg sg : Image) (input : Input size .verify) (fits : im.byteSize < MAX_PROGRAM_BYTES)
  {suffix : Code} (hc : CodeAt im 0x1000#64 (code p n q m ++ suffix))
  (left : p+n ≤ 22016) (right : q+m ≤ 22016) (total : n+m = 92) :
  ∃ t, Done im (initialState (submission kg sg im) .verify input) t
      (code p n q m) (salt input.2.2 p n q m) ∧ CodeAt im t.pc suffix := by
 let s := initialState (submission kg sg im) .verify input
 have init := loaded (kg := kg) (sg := sg) (vf := im) .verify input fits
 have prog : CodeAt im s.pc (code p n q m ++ suffix) := init.pc.symm ▸ hc
 have hz := congrArg (fun i : Input size .verify => i.2.2) init.inputs
 obtain ⟨t,r⟩ := run (first prog) hz left right total
 exact ⟨t, r, r.next prog⟩
#print axioms run
#print axioms initial
end Alias29.U2752.SaltReader
