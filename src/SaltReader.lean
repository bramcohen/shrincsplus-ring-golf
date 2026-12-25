import SaltReaderSplit

/-! §3.4. From a loaded verification signature to the two registers
for the tag-3 packet. No premise on incoming registers or spare bytes.
The reference code reads memory only. -/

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

/-- With both fields in bounds, correctness of the machine extraction
does not itself need disjointness. A codec that writes arbitrary salts
will need that separate hypothesis. -/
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

/-- An arbitrary suffix can start with the digest code. -/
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

/-- A reference prefix for which both pieces of the low limb cross
a word boundary, and the remaining 28 bits cross a third boundary.
The 32-cycle bound is attained. -/
theorem example_run (kg sg : Image) (input : Input size .verify) :
    let vf : Image := ⟨code 63 16 191 76, []⟩
    let s := initialState (submission kg sg vf) .verify input
    let r := salt input.2.2 63 16 191 76
    ∃ t, Steps vf s 32 32 t ∧ t.pc = 0x1080#64 ∧ t.mem = s.mem ∧
      t.getReg .x8 = BitVec.ofNat 64 r.val ∧ t.getReg .x9 = BitVec.ofNat 64 (r.val / 2^64) := by
  let vf : Image := ⟨code 63 16 191 76, []⟩
  have c : CodeAt vf 0x1000#64 (code 63 16 191 76 ++ []) := by
    rw [List.append_nil]
    exact CodeAt.self _ (by decide)
  have fits : vf.byteSize < MAX_PROGRAM_BYTES := by decide
  obtain ⟨t, r, _⟩ := initial kg sg input fits c (by decide) (by decide) (by decide)
  refine ⟨t, r.steps, ?_, r.mem, r.lo, r.hi⟩
  rw [r.pc, (loaded (kg := kg) (sg := sg) (vf := vf) .verify input fits).pc]
  rfl

/-- Empty fields at the end, exact 64/28 split in reverse order,
a split inside the low field, and the longest case. -/
theorem examples :
    (code 22016 0 21924 92).length = 17 ∧
    (code 21924 92 22016 0).length = 17 ∧
    (code 21952 64 0 28).length = 14 ∧
    (code 63 80 0 12).length = 29 ∧
    (code 63 16 191 76).length = 32 := by decide +kernel

#print axioms run
#print axioms initial
#print axioms example_run
#print axioms examples
end Alias29.U2752.SaltReader
