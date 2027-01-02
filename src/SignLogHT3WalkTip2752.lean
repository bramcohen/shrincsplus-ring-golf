import SignLogHT3WalkInsert2752
import TopSeekDispatch

/-!
A tip visit of the HT3 first pass in any image holding the shared seek, hash and twin code
(docs/reduction/HT3FirstPassWalk2752.md, event 3).

* `same_view` : a state with the same memory and the same frame and port registers has the same
  tip, store and modulus facts.
* `saved_layout` : after the tip store, the twin layout over the `n` older records holds and x7
  is unchanged.
* `tip_event` : at seek on a nonroot tip frame with room, the seek tests, the tip query, one
  HASH, the store, the twin scan over the `n` older records and the END save reach resume (x7 = 0)
  with ordinary cost at most `85 + 7n + 8`, as an exact-endpoint `LiveSegment`.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.JoinLabel

variable {im : Image} {b : Word} {s t : MachineState} {m n : Nat}

/-- The registers the tip and store blocks read, other than the frame pointer. -/
def viewRegs : List Reg := [.x4, .x5, .x10, .x11, .x12, .x27]

theorem same_view (mem : t.mem = s.mem) (regs : ∀ r ∈ viewRegs, t.getReg r = s.getReg r) :
    (TopHash.TipReady s → TopHash.TipReady t) ∧ (TopHash.Space s → TopHash.Space t) ∧
      TopHash.modulus t = TopHash.modulus s := by
  have g (p : Word) : t.getMem p = s.getMem p := by
    simp only [MachineState.getMem, mem]
  have x4 := regs .x4 (by decide)
  have trip : TopHash.triple t = TopHash.triple s := by
    rw [TopHash.triple, TopHash.triple, x4, g]
  have slot : TopHash.slot t = TopHash.slot s := by rw [TopHash.slot, TopHash.slot, x4, g]
  have par : TopHash.parent t = TopHash.parent s := by
    rw [TopHash.parent, TopHash.parent, x4, g]
  refine ⟨fun h => ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩, fun h => ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [regs .x5 (by decide)]; exact h.mode
  · rw [regs .x10 (by decide)]; exact h.src
  · rw [regs .x11 (by decide)]; exact h.bytes
  · rw [regs .x12 (by decide)]; exact h.dst
  · rw [regs .x27 (by decide)]; exact h.radix
  · rw [x4]; exact h.nodeFrame
  · rw [trip]; exact h.nodes
  · rw [x4]; exact h.nodeFrame
  · rw [par]; exact h.parentFrame
  · rw [slot]; exact h.dest
  · rw [x4, slot]; exact h.nodeBefore
  · rw [par, slot]; exact h.parentBefore
  · rw [TopHash.modulus, TopHash.modulus, par, g]

/-- After the tip store: the twin layout over the `n` older records, and the mode register. -/
theorem saved_layout {u : MachineState} {a : BitVec 256} {l r : Word} {p : Nat}
    (saved : TopHash.Saved s u a l r p) (lo : 0x2060 ≤ (s.getReg .x4).toNat)
    (aligned : (TopHash.start s).toNat % 8 = 0)
    (entries : (TopHash.start s).toNat + 32*n = (TopHash.slot s).toNat)
    (room : (TopHash.slot s).toNat + 32 ≤ MEMORY_BYTES)
    (frameAligned : (s.getReg .x4).toNat % 8 = 0)
    (before : (s.getReg .x4).toNat + 8 ≤ (TopHash.start s).toNat) :
    TopTwins.Layout u n ∧ u.getReg .x7 = s.getReg .x7 := by
  obtain ⟨q, parsed, pslot, entry⟩ := saved
  have x4q : q.getReg .x4 = s.getReg .x4 := parsed.regs .x4 (by decide)
  have x4u : u.getReg .x4 = s.getReg .x4 := (entry.kept .x4 (by decide)).trans x4q
  have startq : TopHash.start q = TopHash.start s := by
    rw [TopHash.start, TopHash.start, x4q, parsed.mem _ (.inr lo)]
  have x16u : u.getReg .x16 = TopHash.start s := entry.scan.trans startq
  have x8u : u.getReg .x8 = TopHash.slot s := entry.out.trans pslot
  refine ⟨⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩, (entry.kept .x7 (by decide)).trans (parsed.regs .x7 (by decide))⟩
  · rw [x16u]; exact aligned
  · rw [x16u, x8u]; exact entries
  · rw [x8u]; exact room
  · rw [x4u]; exact frameAligned
  · rw [x4u, x16u]; exact before

theorem tip_event (seek : CodeAt im b TopSeek.code)
    (tips : CodeAt im (TopSeek.loc b 65) TopHash.code)
    (twins : CodeAt im (TopSeek.loc b 65 + 308) TopTwins.code)
    (pc : s.pc = b) (nr : s.getReg .x4 ≠ s.getReg .x6) (mode : s.getReg .x7 = 0)
    (span : TopSeek.Span (s.getReg .x4) 64)
    (room : (TopSeek.word s (s.getReg .x4) 4).ult (TopSeek.word s (s.getReg .x4) 8) = true)
    (tip : TopSeek.word s (s.getReg .x4) 16 = 0)
    (ready : TopHash.TipReady s) (space : TopHash.Space s) (fit : Fits m)
    (eq : TopHash.modulus s = divisor m)
    (aligned : (TopHash.start s).toNat % 8 = 0)
    (entries : (TopHash.start s).toNat + 32*n = (TopHash.slot s).toNat)
    (slotRoom : (TopHash.slot s).toNat + 32 ≤ MEMORY_BYTES)
    (frameAligned : (s.getReg .x4).toNat % 8 = 0)
    (before : (s.getReg .x4).toNat + 8 ≤ (TopHash.start s).toNat)
    (hash : Hash) :
    ∃ t u v k, LiveSegment im hash (Eq v) s 1 (6+(79+k)) ∧ k ≤ 7*n+8 ∧
      TopTwins.Exit u v n (TopSeek.loc b 65 + 308) ∧ v.pc = TopSeek.loc b 18 ∧
      TopSeek.Kept s t ∧ t.getReg .x4 = s.getReg .x4 ∧
      hashInput (TopHash.tipState t (TopSeek.loc b 65)) = TopHash.packet (TopHash.tipWords t) ∧
      TopHash.modulus t = divisor m ∧
      TopHash.Saved t u (hash (hashInput (TopHash.tipState t (TopSeek.loc b 65))))
        (TopHash.nonce t) 0 m := by
  obtain ⟨t, visit, tpc, frame, keep⟩ := TopSeek.seek seek pc span
  have r0 : TopSeek.root s = false := by
    rw [TopSeek.root]; exact beq_eq_false_iff_ne.mpr nr
  have f0 : TopSeek.full s = false := by
    rw [TopSeek.full, TopSeek.field, TopSeek.field, room]; rfl
  have t1 : TopSeek.tip s = true := by
    rw [TopSeek.tip, TopSeek.field, tip]; rfl
  simp only [TopSeek.seekPC, TopSeek.seekCost, r0, f0, t1, Bool.false_eq_true, if_false,
    if_true] at visit tpc
  have regs : ∀ r ∈ viewRegs, t.getReg r = s.getReg r := by
    intro r hr
    simp only [viewRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl
    · exact frame
    all_goals exact keep.regs _ (by decide)
  obtain ⟨vt, vs, vm⟩ := same_view keep.mem regs
  obtain ⟨u, path, upc, saved⟩ := tip_saved (vt ready) tips tpc (vs space) fit (vm.trans eq) hash
  have g (p : Word) : t.getMem p = s.getMem p := by
    simp only [MachineState.getMem, keep.mem]
  have st : TopHash.start t = TopHash.start s := by rw [TopHash.start, TopHash.start, frame, g]
  have sl : TopHash.slot t = TopHash.slot s := by rw [TopHash.slot, TopHash.slot, frame, g]
  obtain ⟨lay, x7u⟩ := saved_layout saved (by rw [frame]; exact ready.nodeFrame.lo)
    (by rw [st]; exact aligned) (by rw [st, sl]; exact entries) (by rw [sl]; exact slotRoom)
    (by rw [frame]; exact frameAligned) (by rw [frame, st]; exact before)
  obtain ⟨v, k, path2, le, exit⟩ := then_twins path twins upc lay
  refine ⟨t, u, v, k, LiveSegment.steps visit path2, le, exit, ?_, keep, frame, ((vt ready).call tips tpc).input, vm.trans eq, saved⟩
  rw [exit.pc, x7u, keep.regs .x7 (by decide), mode, TopTwins.target, if_pos rfl, TopSeek.loc,
    TopSeek.loc]
  bv_omega
#print axioms same_view
#print axioms saved_layout
#print axioms tip_event

end Alias29.U2752.SignerLog.HT3Walk
