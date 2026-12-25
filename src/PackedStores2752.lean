import PackedFields2752

/-! §3.2 and §3.7. Connect individual source limbs to output stores
and to the verifier's path reader. This is one possible RV64 register
assignment. Instruction fetches, source values and intervening code
are obligations for a signer implementation. -/

namespace Alias29.U2752.Pack.Fields
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Wire (unpackWord)
open Alias29.U2754.Images.Format (Digits)
open PathSlots (radices)
set_option autoImplicit false

/-- x5 accumulates one destination word. x6 supplies its keep mask,
then each unshifted field limb in order. -/
def clear (s : MachineState) := execInstrBr s (.AND .x5 .x5 .x6)

def Part.input : Part → Word
  | .left x _ | .right x _ => x

def Part.op : Part → Instr
  | .left _ n => .SLLI .x6 .x6 n
  | .right _ n => .SRLI .x6 .x6 n

def combine (s : MachineState) (a : Part) :=
  execInstrBr (execInstrBr s a.op) (.OR .x5 .x5 .x6)

def Stored (s t : MachineState) := ∀ j < 344, t.getMem (addr 80 j) = s.getMem (addr 80 j)

/-- Gaps can supply the next input. Count them separately from each
two-instruction shift and OR pair. -/
inductive AddParts (image : Image) :
    List Part → MachineState → Nat → Nat → MachineState → Prop where
  | done (s) : AddParts image [] s 0 0 s
  | gap {xs s t u k c m h} (run : Steps image s k c t)
      (keep : Stored s t) (acc : t.getReg .x5 = s.getReg .x5)
      (tail : AddParts image xs t m h u) : AddParts image xs s (k+m) (c+h) u
  | part {x xs s t k c} (input : s.getReg .x6 = x.input)
      (shift : fetch image s = some (.base x.op))
      (add : fetch image (execInstrBr s x.op) = some (.base (.OR .x5 .x5 .x6)))
      (tail : AddParts image xs (combine s x) k c t) : AddParts image (x::xs) s k c t

variable {image : Image} {s t u : MachineState} {xs : List Part} {k c : Nat}

theorem AddParts.run (r : AddParts image xs s k c t) :
    Steps image s (2*xs.length+k) (2*xs.length+c) t ∧
    t.getReg .x5 = s.getReg .x5 ||| merge xs ∧ Stored s t := by
  induction r with
  | done => exact ⟨.refl _, (BitVec.or_zero).symm, fun _ _ => rfl⟩
  | gap run keep acc _ ih =>
    exact ⟨(run.trans ih.1).of_eq (by omega) (by omega), ih.2.1.trans (by rw [acc]),
      fun j hj => (ih.2.2 j hj).trans (keep j hj)⟩
  | @part x xs s t k c input shift add _ ih =>
    have pair : Steps image s 2 2 (combine s x) ∧
        (combine s x).getReg .x5 = s.getReg .x5 ||| x.value ∧ Stored s (combine s x) := by
      cases x with
      | left z n =>
        refine ⟨.step shift rfl (.step add rfl (.refl _)), ?_, fun _ _ => rfl⟩
        change s.getReg .x5 ||| s.getReg .x6 <<< n.toNat = _
        rw [input]
        rfl
      | right z n =>
        refine ⟨.step shift rfl (.step add rfl (.refl _)), ?_, fun _ _ => rfl⟩
        change s.getReg .x5 ||| s.getReg .x6 >>> n.toNat = _
        rw [input]
        rfl
    refine ⟨(pair.1.trans ih.1).of_eq (by rw [List.length_cons]; omega)
      (by rw [List.length_cons]; omega), ?_,
      fun j hj => (ih.2.2 j hj).trans (pair.2.2 j hj)⟩
    rw [ih.2.1, pair.2.1, merge, BitVec.or_assoc]

variable {old : Signature} {p : Nat} {ws : List Nat} {d : Digits (radices ws)}
  {ids : List Nat}

/-- Use the actual accumulator for the state following each SD.
No constructor asks for an already packed signature word. -/
def save (t : MachineState) (j : Nat) :=
  (t.setMem (addr 80 j) (t.getReg .x5)).setPC (t.pc + 4)

inductive Emit (image : Image) (old : Signature) (p : Nat) (ws : List Nat)
    (d : Digits (radices ws)) :
    List Nat → MachineState → Nat → Nat → MachineState → Prop where
  | done (s : MachineState) : Emit image old p ws d [] s 0 0 s
  | gap {ids : List Nat} {s t u : MachineState} {k c m h : Nat} (run : Steps image s k c t)
      (keep : Stored s t) (tail : Emit image old p ws d ids t m h u) :
      Emit image old p ws d ids s (k+m) (c+h) u
  | word {j : Nat} {ids : List Nat} {s t u : MachineState} {k c m h : Nat}
      {base : Reg} {off : BitVec 12} (hj : j < 344)
      (outside : keepMask p ws.sum j ≠ 0 → s.getReg .x5 = unpackWord old j)
      (mask : s.getReg .x6 = keepMask p ws.sum j)
      (start : fetch image s = some (.base (.AND .x5 .x5 .x6)))
      (insert : AddParts image (parts j ws d p) (clear s) k c t)
      (store : fetch image t = some (.base (.SD base .x5 off)))
      (dst : t.getReg base + signExtend12 off = addr 80 j)
      (tail : Emit image old p ws d ids (save t j) m h u) :
      Emit image old p ws d (j::ids) s (k+m) (c+h) u

/-- Masks, shifts and ORs only. Writes charges the SDs. -/
def work (p : Nat) (ws : List Nat) (d : Digits (radices ws)) (ids : List Nat) :=
  (ids.map fun j => 1 + 2*(parts j ws d p).length).sum

theorem Emit.writes (r : Emit image old p ws d ids s k c t) :
    Writes image (pack old p ws d) ids s (work p ws d ids+k) (work p ws d ids+c) t := by
  induction r with
  | done => exact .nil _
  | @gap ids s t u k c m h run keep _ ih =>
    rw [show work p ws d ids + (k+m) = k+(work p ws d ids + m) by omega,
      show work p ws d ids + (c+h) = c+(work p ws d ids + h) by omega]
    exact .gap run keep ih
  | @word j ids s t u k c m h base off hj outside mask start insert store dst _ ih =>
    have init : Steps image s 1 1 (clear s) := .step start rfl (.refl _)
    obtain ⟨run, acc, keep⟩ := insert.run
    have value : t.getReg .x5 = unpackWord (pack old p ws d) j := by
      rw [acc, word_at old p d hj]
      change (s.getReg .x5 &&& s.getReg .x6) ||| _ = _
      rw [mask]
      by_cases h : keepMask p ws.sum j = 0
      · simp [Fields.word, h]
      · rw [outside h]; rfl
    rw [show save t j = put t (pack old p ws d) j by unfold save put; rw [value]] at ih
    have head := Writes.sd hj store dst value ih
    have step := Writes.gap (init.trans run) (fun j hj => keep j hj) head
    have cost : work p ws d (j::ids) = 1 + 2*(parts j ws d p).length + work p ws d ids := by
      simp [work]
    rw [cost, show 1 + 2*(parts j ws d p).length + work p ws d ids + (k+m) =
      1 + (2*(parts j ws d p).length+k) + (work p ws d ids+m) by omega,
      show 1 + 2*(parts j ws d p).length + work p ws d ids + (c+h) =
      1 + (2*(parts j ws d p).length+c) + (work p ws d ids+h) by omega]
    exact step

private theorem sum_range (f : Nat → Nat) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- 344 masks, at most 144 shift/OR pairs, and 344 stores. Source
loads, pointer updates and all other gap instructions are additional. -/
theorem work_bound (p : Nat) (d : Digits (radices ws))
    (size : ws.length = 36) (order : ids.Perm (List.range 344)) :
    344 + work p ws d ids ≤ 976 := by
  unfold work
  rw [(order.map _).sum_eq, sum_range, Finset.sum_add_distrib, ← Finset.mul_sum]
  have count := parts_bound p ws d
  rw [size] at count
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  omega

/-- Budget the extra work explicitly under the predecessor's allowance. -/
theorem Emit.bounded (r : Emit image old p ws d ids s k c t)
    (hlen : ws.length = 36) (order : ids.Perm (List.range 344))
    (hk : k ≤ 79024) (hc : c ≤ 79024) :
    Steps image s (344+(work p ws d ids+k)) (344+(work p ws d ids+c)) t ∧
      344+(work p ws d ids+k) ≤ 80000 ∧ 344+(work p ws d ids+c) ≤ 80000 ∧
      readOutput size layout .sign t = pack old p ws d := by
  have limit := work_bound p d hlen order
  exact r.writes.bounded order (by omega) (by omega)

/-- Even a partial trace suffices if it stores every word intersecting
the strip. This also covers an empty strip with no stores. -/
theorem Emit.strip (r : Emit image old p ws d ids s k c t)
    (cover : ∀ i < ws.sum, (p+i)/64 ∈ ids)
    (widths : ∀ w ∈ ws, w ≤ 128) (bounds : p + ws.sum ≤ 22016) :
    PathMemory.read t p ws.sum = bits ws d := by
  have eq (j : Nat) : PathMemory.addr j = addr 80 j := by
    unfold PathMemory.addr addr
    rw [BitVec.ofNat_add]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [PathMemory.bit t hi, PathMemory.word, eq, r.writes.word _ (by omega),
    if_pos (cover i hi), unpackWord, BitVec.getLsbD_extractLsb',
    Nat.div_add_mod, pack_bit old p d widths (by omega), if_pos (by omega),
    Nat.add_sub_cancel_left]
  simp [Nat.mod_lt _ (by decide : 0 < 64)]

/-- Read back any selected low field from the stored signature and
from a fresh verifier input carrying that same output. -/
theorem Emit.readback (r : Emit image old p ws d ids s k c t)
    (cover : ∀ j < 344, j ∈ ids) (hlen : ws.length = 36)
    (widths : ∀ w ∈ ws, w ≤ 128) (bounds : p + ws.sum ≤ 22016)
    {a b : Fin 2} (slot : PathSlots.Slot a b) (kg vf : Image)
    (small : vf.byteSize < MAX_PROGRAM_BYTES) (msg : Message) (pk : PublicKey) :
    let index := (PathSlots.address slot).val
    let pos := p + PathSlots.offset ws index
    let len := ws.getD index 0
    let input : Input size .verify := (msg, pk, readOutput size layout .sign t)
    let fresh := initialState (submission kg image vf) .verify input
    PathSlots.digit (radices ws) d index = some (PathMemory.read t pos len).toNat ∧
      PathMemory.read fresh pos len = PathMemory.read t pos len := by
  have sig : readBuffer t 80 2752 = pack old p ws d := r.writes.output cover
  have result := PathMemory.slot hlen bounds sig slot
  dsimp only at result ⊢
  have value := result.2.2.2
  rw [unpack old d widths bounds] at value
  refine ⟨value, ?_⟩
  exact (PathMemory.initial (kg := kg) (sg := image)
    (msg, pk, readOutput size layout .sign t) small result.1).trans
    (PathMemory.read_eq (x := readOutput size layout .sign t) (s := t) rfl result.1).symm

#print axioms AddParts.run
#print axioms Emit.writes
#print axioms work_bound
#print axioms Emit.bounded
#print axioms Emit.strip
#print axioms Emit.readback
end Alias29.U2752.Pack.Fields
