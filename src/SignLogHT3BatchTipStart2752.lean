import SignLogHT3BatchTipRun2752

/-!
The start of the tip phase (docs/reduction/SignLogHT3WalkReturnPlan2752.md, "Descent design").
At the batch start (`Start`, the seek of frame 823 in mode one) `Snap` holds at 823 against
the state itself, given the installer's output words and widened footprint (`Outs`), the lists
above `0xc0000`, and the saved link outside the written area.

* `read_static` : a word in a never-written frame doubleword reads as in the installer state.
* `Snap.of_start` : the bridge.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {b : Word} {r v : MachineState} {M : Nat → Nat}
variable {c st : Nat → Nat} {cur : Nat → Word}

theorem read_static (heap : Heap r v c st cur) (shape : Shape r M) {j : Nat} (lo : 1 ≤ j)
    (hj : j < 824) (d e : Nat) (hd : d < 64) (h8 : d % 8 = 0) (h0 : d ≠ 0) (h24 : d ≠ 24)
    (he : e < 8) :
    TopBatch.read v ((frame j).toNat + d + e) = TopBatch.read r ((frame j).toNat + d + e) := by
  apply read_of_word
  have a : alignToDword (TopBatch.w ((frame j).toNat + d + e)) = frame j + BitVec.ofNat 64 d := by
    apply BitVec.eq_of_toNat_eq
    rw [align_nat (by rw [frame_nat (by omega)]; omega), frame_add_nat hj d hd, frame_nat (by omega)]
    omega
  rw [a]; exact heap.static shape lo hj d hd h8 h0 h24

theorem Snap.of_start {cur₀ : Nat → Word} (h : Start b r M c st cur₀ v) (root : r.getReg .x6 = frame 1)
    (ports : TopHash.Ports r) (outs : Outs r) (above : ∀ j, 2 ≤ j → j < 824 → 0xc0000 ≤ listStart r j)
    (free : ¬ Written r 0xb2000) :
    ∃ cur, Snap b r M 823 c st cur v v ∧ JoinsOk r c st cur ∧ ∀ j, 2 ≤ j → cur j = cur₀ j := by
  obtain ⟨cur, heap, jo, ag⟩ := h.heap
  have sh := h.shape
  have ls (j : Nat) (j1 : 1 ≤ j) (hj : j < 824) : listStart v j = listStart r j := heap.start j j1 hj
  have os (j : Nat) (j1 : 1 ≤ j) (hj : j < 824) : outStart v j = outStart r j := by
    unfold outStart; rw [ls j j1 hj]
  have st' (j : Nat) (j1 : 1 ≤ j) (hj : j < 824) (d : Nat) (hd : d < 64) (h8 : d % 8 = 0)
      (h0 : d ≠ 0) (h24 : d ≠ 24) :
      v.getMem (frame j + BitVec.ofNat 64 d) = r.getMem (frame j + BitVec.ofNat 64 d) :=
    heap.static sh j1 hj d hd h8 h0 h24
  have shapeV : Shape v M := by
    refine ⟨fun j a b => (ls j (by omega) b) ▸ sh.listLo j a b,
      fun j a b => (ls j (by omega) b) ▸ sh.listAlign j a b,
      fun j a b => (ls j (by omega) b) ▸ sh.listTop j a b,
      fun j k a b c' => by
        rw [ls j (by omega) (by omega), ls k (by omega) c']; exact sh.apart j k a b c',
      fun j a b => ?_, fun j a b => ?_, fun j a b => ?_, fun j a b => ?_, fun j a b => ?_⟩
    · have e : lo32 v (frame j + 8) = lo32 r (frame j + 8) := by
        unfold lo32; rw [show (frame j + 8 : Word) = frame j + BitVec.ofNat 64 8 from rfl,
          st' j (by omega) b 8 (by decide) (by decide) (by decide) (by decide)]
      rw [e, ls j (by omega) b]; exact sh.limit j a b
    · have e : lo32 v (frame j + 16) = lo32 r (frame j + 16) := by
        unfold lo32; rw [show (frame j + 16 : Word) = frame j + BitVec.ofNat 64 16 from rfl,
          st' j a b 16 (by decide) (by decide) (by decide) (by decide)]
      rw [e]; exact sh.left j a b
    · have e : hi32 v (frame j + 16) = hi32 r (frame j + 16) := by
        unfold hi32; rw [show (frame j + 16 : Word) = frame j + BitVec.ofNat 64 16 from rfl,
          st' j (by omega) b 16 (by decide) (by decide) (by decide) (by decide)]
      rw [e]; exact sh.parent j a b
    · have e : hi32 v (frame j + 8) = hi32 r (frame j + 8) := by
        unfold hi32; rw [show (frame j + 8 : Word) = frame j + BitVec.ofNat 64 8 from rfl,
          st' j a (by omega) 8 (by decide) (by decide) (by decide) (by decide)]
      rw [e]; exact sh.modulus j a b
    · have e : lo32 v (frame j + 40) = lo32 r (frame j + 40) := by
        unfold lo32; rw [show (frame j + 40 : Word) = frame j + BitVec.ofNat 64 40 from rfl,
          st' j (by omega) b 40 (by decide) (by decide) (by decide) (by decide)]
      rw [e]; exact sh.nodes j a b
  have heapV : Heap v v c st cur :=
    ⟨fun _ _ _ => rfl, fun j a b => by rw [heap.finish j a b, ls j (by omega) b], heap.bound,
      heap.step, heap.cursor, fun _ _ => rfl⟩
  have k (i : Reg) (hi : i ∈ kept) : v.getReg i = r.getReg i := h.regs i hi
  obtain ⟨a1, a2, a3, a4, a5⟩ := ports
  refine ⟨cur, ⟨h.pc, h.mode, h.ptr, by omega, by omega, heapV, shapeV, fun j k' a b c' => ?_,
    fun j a b => ?_, fun j a b => ?_, fun j a b => ?_, fun j a b => ?_, fun j a b => by omega,
    h.records, ⟨(k .x5 (by simp [kept])).trans a1, (k .x10 (by simp [kept])).trans a2,
      (k .x11 (by simp [kept])).trans a3, (k .x12 (by simp [kept])).trans a4,
      (k .x27 (by simp [kept])).trans a5⟩, (k .x6 (by simp [kept])).trans root, h.regs, ls,
    heap.outside _ free⟩, jo, ag⟩
  · rw [ls j (by omega) (by omega), ls k' (by omega) c']; exact outs.apart j k' a b c'
  · rw [ls j (by omega) b]; exact outs.top j a b
  · rw [ls j (by omega) b]; exact above j a b
  · have := read_static heap sh (by omega) b 48 0 (by decide) (by decide) (by decide) (by decide)
      (by decide)
    rw [Nat.add_zero] at this
    rw [this, os j (by omega) b]; exact outs.out j a b
  · have hj : j < 824 := by omega
    have r52 := read_static heap sh (by omega) hj 48 4 (by decide) (by decide) (by decide)
      (by decide) (by decide)
    have r56 := read_static heap sh (by omega) hj 56 0 (by decide) (by decide) (by decide)
      (by decide) (by decide)
    rw [Nat.add_zero] at r56
    rw [show (frame j).toNat + 52 = (frame j).toNat + 48 + 4 by omega, r52, r56, os j (by omega) hj,
      show (frame j).toNat + 48 + 4 = (frame j).toNat + 52 by omega]
    exact ⟨outs.used j a hj, outs.stop j a hj⟩

#print axioms Snap.of_start

end Alias29.U2752.SignerLog.HT3Walk
