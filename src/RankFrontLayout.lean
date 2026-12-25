import RankFrontData

/-! §3.4. Recover the complete split-decoder data from the actual
verification loader. There may be any multiple of sixteen bytes of
unrelated data before it. This fixes the pointers without depending
on the total code size or on the length of that data prefix. -/

namespace Alias29.U2752.RankFront
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
attribute [local irreducible] data controls control SuffixBank.encode

variable {vf : Image} {before : List Byte}

/-- Leave the competition's strict inequality intact. All code and
the preceding data together have to fit into the remaining space. -/
theorem budget (placement : vf.data = before ++ data) :
    vf.byteSize < MAX_PROGRAM_BYTES ↔ 4*vf.code.length + before.length < 963328 := by
  rw [Image.byteSize, placement, List.length_append, bytes.1]
  unfold MAX_PROGRAM_BYTES
  omega

theorem base (limit : vf.byteSize < MAX_PROGRAM_BYTES) (placement : vf.data = before ++ data)
    (align : before.length % 16 = 0) : dataBase vf + before.length = start := by
  have size := (budget placement).mp limit
  rw [dataBase, placement, List.length_append, bytes.1]
  unfold MEMORY_BYTES start
  omega

private theorem readControl {s : MachineState}
    (load : ∀ j (hj : j < 1536),
      s.getByte (BitVec.ofNat 64 (start+j)) = controls[j]'(by rw [control_size]; exact hj))
    (i : Nat) (hi : i < 192) :
    s.getMem (BitVec.ofNat 64 (start + 8*i)) = control i := by
  have loc : (BitVec.ofNat 64 start).toNat = start := rfl
  have byte (b : Nat) (hb : b < 8) :
      extractByte (s.getMem (BitVec.ofNat 64 (start + 8*i))) b = extractByte (control i) b := by
    have got := getByte_aligned_eq s (BitVec.ofNat 64 start) (by decide) i b hb
      (by rw [loc]; unfold start; omega)
    rw [loc, bv_ofNat_add, load _ (by omega), byte_at i b hi hb] at got
    exact got.symm
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := congrArg (fun x : Byte => x.getLsbD (j%8)) (byte (j/8) (by omega))
  simp only [extractByte_getLsbD, Nat.mod_lt j (by decide : 0 < 8), decide_true, Bool.true_and,
    show j / 8 * 8 + j % 8 = j by omega] at h
  exact h

theorem initial (kg sg : Image) (input : Input size .verify)
    (limit : vf.byteSize < MAX_PROGRAM_BYTES) (placement : vf.data = before ++ data)
    (align : before.length % 16 = 0) :
    Loaded (initialState (submission kg sg vf) .verify input) := by
  have loc := base limit placement align
  have written : vf.data = before ++ controls ++ SuffixBank.encode SuffixBank.tables := by
    rw [placement, data, List.append_assoc]
  constructor
  · have bankData := SuffixBank.initial (bank := SuffixBank.tables) kg sg vf input limit
      (before ++ controls) [] (by rw [List.append_nil, written])
      (by rw [List.length_append, control_size]; omega)
    rw [List.length_append, ← Nat.add_assoc, loc, ← bytes.2.2] at bankData
    exact bankData
  · apply readControl
    intro j hj
    have off : before.length+j < vf.data.length := by
      rw [placement, List.length_append, bytes.1]
      omega
    have got : (initialState (submission kg sg vf) .verify input).getByte
        (BitVec.ofNat 64 (dataBase vf + (before.length+j))) = vf.data[before.length+j] :=
      (loaded (kg:=kg) (sg:=sg) (vf:=vf) .verify input limit).data _ off
    rw [← Nat.add_assoc, loc] at got
    rw [got]
    simp only [written, List.getElem_append_left (by rw [List.length_append, control_size]; omega :
      before.length+j < (before ++ controls).length), List.getElem_append_right
      (Nat.le_add_right _ _), Nat.add_sub_cancel_left]

#print axioms budget
#print axioms base
#print axioms initial
end Alias29.U2752.RankFront
