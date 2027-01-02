import TopHashStore
import WordMem

/-! Read back the HT3 list entry and compose the store instructions
with the tip and nonroot pair simulations. -/
namespace Alias29.U2752.TopHash
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open Uniform2752.JoinLabel
set_option autoImplicit false
set_option maxRecDepth 8500
set_option maxHeartbeats 1200000

variable {s t : MachineState} {im : Image} {base : Word}
  {a : BitVec 256} {l r : Word} {m : Nat}

private theorem low_half (w x y : Word) :
    extractWord32 (replaceWord32 (replaceWord32 w 0 (x.truncate 32)) 1 (y.truncate 32)) 0 =
    x.truncate 32 := by
  rw [(WordMem.extractWord32_replaceWord32_other _ _).2,
      (WordMem.extractWord32_replaceWord32_same _ _).1]

private def halves (w x y : Word) :=
  replaceWord32 (replaceWord32 w 0 (x.truncate 32)) 1 (y.truncate 32)

/-- The two SW pairs splice both halves. The initial contents of an
entry can be arbitrary. -/
private theorem entry_mem (data : Parsed t s a l r) (base p : Word) :
    (stored s base).getMem p =
      if p = slot s + 24 then
        halves (s.getMem (slot s + 24))
          (residue (modulus s) (a.extractLsb' 0 64) (mid a)) 0
      else if p = slot s + 16 then halves (s.getMem (slot s + 16)) l r
      else if p = slot s + 8 then high a
      else if p = slot s then a.extractLsb' 0 64
      else s.getMem p := by
  simp only [stored, SymState.toState_getMem, store.res, memEval_cons, memEval_nil,
    Addr.eval, E.eval, UnOp.eval, BinOp.eval, BitVec.add_zero,
    data.x13, data.x14, data.x15, data.left, data.right]
  rfl

theorem Parsed.entry (data : Parsed t s a l r) (space : Space s)
    (fit : Fits m) (modEq : modulus s = divisor m) (base : Word) :
    Entry s (stored s base) a l r m := by
  have ne (d e : Word) (h : d ≠ e) : slot s + d ≠ slot s + e :=
    fun eq => h ((BitVec.add_right_inj _).mp eq)
  have ne0 (d : Word) (h : 0 ≠ d) : slot s ≠ slot s + d := by
    simpa using ne 0 d h
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl s _, ?_⟩
  · rw [entry_mem data, if_neg (ne0 _ (by decide)), if_neg (ne0 _ (by decide)),
      if_neg (ne0 _ (by decide)), if_pos rfl]
  · rw [entry_mem data, if_neg (ne _ _ (by decide)), if_neg (ne _ _ (by decide)), if_pos rfl]
  · rw [entry_mem data, if_neg (ne _ _ (by decide)), if_pos rfl]
    exact low_half _ _ _
  · rw [entry_mem data, if_neg (ne _ _ (by decide)), if_pos rfl]
    exact (WordMem.extractWord32_replaceWord32_same _ _).2
  · have bound := (Nat.mod_lt (a.toNat % 2^120) fit.1).trans_le fit.2.1
    rw [entry_mem data, if_pos rfl, halves, low_half, modEq, BitVec.truncate_eq_setWidth,
      BitVec.toNat_setWidth, residue_eq fit, Nat.mod_eq_of_lt (by omega : a.toNat % 2^120 % m < 2^32)]
  · rw [entry_mem data, if_pos rfl]
    exact (WordMem.extractWord32_replaceWord32_same _ _).2
  · intro p hp
    have out (d : Word) (hd : d.toNat < 32) : p ≠ slot s + d := by
      have := space.dest.hi
      have small : MEMORY_BYTES < 2^64 := by decide
      intro e
      rw [e, BitVec.toNat_add_of_lt (by omega)] at hp
      omega
    rw [entry_mem data, if_neg (out _ (by decide)), if_neg (out _ (by decide)),
      if_neg (out _ (by decide)), if_neg (by rintro rfl; omega)]

/-- Reconstruct the entire stored value, including the high radix-131 digit. -/
theorem Entry.value (e : Entry s t a l r m) :
    (t.getMem (slot s)).toNat + 2^64 * (t.getMem (slot s + 8)).toNat =
    a.toNat % 2^120 + (a.extractLsb' 128 64).toNat % 131 * 2^120 := by
  have bits : a.toNat % 2^120 = (a.extractLsb' 0 64).toNat + 2^64 * (mid a).toNat := by
    rw [← low_val]
    exact parts (.inr rfl) a
  have bound : (mid a).toNat < 2^56 := by
    rw [mid, bv_shl_shr_toNat _ 8 (by decide)]
    exact Nat.mod_lt _ (by decide)
  have dig : (digit a).toNat = (a.extractLsb' 128 64).toNat % 131 := rfl
  have small : (digit a).toNat <<< 56 < 2^64 := by
    rw [dig, Nat.shiftLeft_eq]
    omega
  rw [e.lo, e.hi, high, BitVec.or_comm, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    Nat.mod_eq_of_lt small, nat_lor_eq_add_of_shift bound, dig, bits]
  ring

/-- Packet and reply writes preserve the cursor and the parent frame
read by the store routine. All address hypotheses refer to the input. -/
theorem Space.move (h : Space s) (f : Frame s t) :
    Space t ∧ slot t = slot s ∧ modulus t = modulus s := by
  have above {p : Word} (hp : Span p 64) (i : Word) (bound : i.toNat < 64) :
      t.getMem (p + i) = s.getMem (p + i) := by
    apply f.mem
    right
    have lower := hp.lo
    have upper := hp.hi
    have small : MEMORY_BYTES < 2^64 := by decide
    rw [BitVec.toNat_add_of_lt (by omega)]
    omega
  have reg : t.getReg .x4 = s.getReg .x4 := f.regs _ (by decide)
  have d : slot t = slot s := by
    rw [slot, slot, reg, f.mem _ (.inr h.nodeFrame.lo)]
  have p : parent t = parent s := by
    rw [parent, parent, reg, above h.nodeFrame _ (by decide)]
  refine ⟨?_, d, ?_⟩
  · constructor <;> simp only [reg, d, p]
    exacts [h.nodeFrame, h.parentFrame, h.dest, h.nodeBefore, h.parentBefore]
  · rw [modulus, modulus, p, above h.parentFrame _ (by decide)]

def Saved (s u : MachineState) (a : BitVec 256) (l r : Word) (m : Nat) : Prop :=
  ∃ t, Parsed s t a l r ∧ slot t = slot s ∧ Entry t u a l r m

private theorem save {w : Nat → Word} {k c : Nat}
    (block : CodeAt im base code) (space : Space s) (fit : Fits m) (eq : modulus s = divisor m)
    (sim : SimRun im s (hQuery (packet w)) k
      (fun t a cost => t.pc = base+236 ∧ Parsed s t a l r ∧ cost = ⟨k,c,1,1⟩)) :
    SimRun im s (hQuery (packet w)) (k+18)
      (fun u a cost => u.pc = base+308 ∧ Saved s u a l r m ∧ cost = ⟨k+18,c+33,1,1⟩) := by
  refine SimRun.then_steps_var sim ?_
  rintro t a _ ⟨pc, data, rfl⟩ _
  obtain ⟨room, pos, md⟩ := space.move data.toFrame
  exact ⟨_,_,_,le_rfl, room.steps block pc, rfl,
    ⟨t, data, pos, data.entry room fit (md.trans eq) base⟩, rfl⟩

theorem TipReady.saved (h : TipReady s) (block : CodeAt im base code) (pc : s.pc = base)
    (space : Space s) (fit : Fits m) (eq : modulus s = divisor m) :
    SimRun im s (hQuery (packet (tipWords s))) 62
      (fun u a cost => u.pc = base+308 ∧ Saved s u a (nonce s) 0 m ∧ cost = ⟨62,209,1,1⟩) :=
  save block space fit eq (c := 176) (h.sim block pc)

theorem PairReady.saved (h : PairReady s) (block : CodeAt im base code) (pc : s.pc = base+136)
    (space : Space s) (fit : Fits m) (eq : modulus s = divisor m) :
    SimRun im s (hQuery (packet (pairWords s))) 43
      (fun u a cost => u.pc = base+308 ∧ Saved s u a (s.getReg .x17) (s.getReg .x18) m ∧
        cost = ⟨43,190,1,1⟩) :=
  save block space fit eq (c := 157) (h.sim block pc)

end Alias29.U2752.TopHash
