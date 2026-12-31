import SaltReaderField

/-! §3.4. Form a limb from the low fragment followed by the high
fragment. An empty fragment costs no instructions if the other is
nonempty. Only an interior split uses a shift and an OR. -/

namespace Alias29.U2752.SaltReader
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open PathMemory
set_option autoImplicit false

variable {im : Image} {s t : MachineState} {p q n m : Nat} {z : Bytes 2752}

/-- Little-endian concatenation, with the first field in the low bits. -/
def limb (z : Bytes 2752) (p n q m : Nat) : Word :=
  (z.extractLsb' q m ++ z.extractLsb' p n).setWidth 64

def collect (p n q m : Nat) : Code :=
  if n = 0 then field q m else if m = 0 then field p n else
    field p n ++ ([0x000e0f13] ++ (field q m ++ [shl n, 0x01cf6e33]))

structure Limb (im : Image) (s t : MachineState) (c : Code) (x : Word) : Prop
    extends Run im s t c where
  value : t.getReg .x28 = x
  hi : t.getReg .x9 = s.getReg .x9

private theorem combine (x : BitVec n) (y : BitVec m) (h : n < 64) :
    x.setWidth 64 ||| (y.setWidth 64 <<< (BitVec.ofNat 6 n).toNat) = (y ++ x).setWidth 64 := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  by_cases small : i < n
  · simp [hi, small]
  · rw [BitVec.getLsbD_of_ge x i (Nat.le_of_not_lt small)]
    simp [hi, small, show i-n < 64 by omega]

theorem collect_run (h : CodeAt im s.pc (collect p n q m)) (hz : readBuffer s 80 2752 = z)
    (left : p+n ≤ 22016) (right : q+m ≤ 22016) (size : n+m ≤ 64) :
    ∃ t, Limb im s t (collect p n q m) (limb z p n q m) := by
  rw [collect] at h ⊢
  by_cases nl : n = 0
  · subst n
    rw [if_pos rfl] at h ⊢
    obtain ⟨u,r⟩ := field_run h hz right (by omega)
    refine ⟨u, ⟨r.toRun, r.value.trans ?_, r.hi⟩⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [limb, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    simp
  rw [if_neg nl] at h ⊢
  by_cases nr : m = 0
  · subst m
    rw [if_pos rfl] at h ⊢
    obtain ⟨u,r⟩ := field_run h hz left (by omega)
    refine ⟨u, ⟨r.toRun, r.value.trans ?_, r.hi⟩⟩
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [limb, BitVec.getLsbD_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
    split
    · rfl
    · rw [BitVec.getLsbD_of_ge _ i (by omega), BitVec.getLsbD_of_ge _ (i-n) (by omega)]
  rw [if_neg nr] at h ⊢
  obtain ⟨a,ra⟩ := field_run (first h) hz left (by omega)
  have ha := ra.next h
  let b := execInstrBr a (.ADDI .x30 .x28 0)
  have ab : Run im a b [0x000e0f13] := ⟨.step (ha.fetch a rfl) rfl (.refl _), rfl, rfl⟩
  have hb := ab.next ha
  obtain ⟨c,rc⟩ := field_run (first hb) ((ra.trans ab).input hz) right (by omega)
  have hc := rc.next hb
  let d := execInstrBr c (.SLLI .x28 .x28 (BitVec.ofNat 6 n))
  let e := execInstrBr d (.OR .x28 .x30 .x28)
  have ce : Run im c e [shl n, 0x01cf6e33] := by
    refine ⟨.step ((hc.fetch c rfl).trans (decode_shl _)) rfl
      (.step (hc.tail.fetch d rfl) rfl (.refl _)), ?_, rfl⟩
    change c.pc + 4#64 + 4#64 = c.pc + 8#64
    rw [BitVec.add_assoc]
    rfl
  refine ⟨e, ⟨ra.trans (ab.trans (rc.trans ce)), ?_, rc.hi.trans ra.hi⟩⟩
  change c.getReg .x30 ||| (c.getReg .x28 <<< (BitVec.ofNat 6 n).toNat) = _
  have saved : b.getReg .x30 = a.getReg .x28 := BitVec.add_zero _
  rw [rc.saved, saved, ra.value, rc.value, combine _ _ (by omega)]
  rfl

theorem size_split (p n q m : Nat) : (collect p n q m).length ≤ 21 := by
  have := field_size p n
  have := field_size q m
  unfold collect
  split
  · omega
  split
  · omega
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

#print axioms collect_run
end Alias29.U2752.SaltReader

-- rss41002
