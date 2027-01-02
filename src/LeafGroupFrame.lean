import LeafPrfBridge

/-! The repeated HT3 group invariant. The tree index at packet offset
eight survives conversion, all 22 chains of every leaf, and dispatch. -/

namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

variable {m : Mode} {s t : MachineState} {h : Hash} {g : Nat} {seed : BitVec 128}
  {answers : List (BitVec 256)}

private theorem frame_low (q : Group m h s t g) (a : Word)
    (ha : a.toNat < 0x2000 ∨ a.toNat = 0x2008) : t.getMem a = s.getMem a := by
  apply q.frame
  · unfold LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers
    exact ⟨by omega, by omega⟩
  · unfold OutsideLeaves OutsideLoop Outside
    exact ⟨⟨⟨by omega, fun _ => ⟨by omega, by omega⟩⟩, by omega⟩, by omega⟩

theorem Group.tree (q : Group m h s t g) : t.getMem 0x2008 = s.getMem 0x2008 :=
  frame_low q _ (by decide)

theorem Group.keep_seed (q : Group m h s t g) (sk : TreeLeaf.Seed s seed) : TreeLeaf.Seed t seed :=
  ⟨(frame_low q _ (by decide)).trans sk.lo, (frame_low q _ (by decide)).trans sk.hi⟩

theorem Group.saved (q : Group m h s t g) (hg : g < 35) :
    t.getMem 0xb2000 = s.getMem 0xb2000 ∧ t.getMem 0xb2008 = s.getMem 0xb2008 ∧
      t.getReg .x1 = s.getReg .x1 ∧ t.getReg .x2 = s.getReg .x2 := by
  have bound : 12*g+LeafMark.size g ≤ 412 := by unfold LeafMark.size; omega
  have f (a : Word) (lo : 0xb2000 ≤ a.toNat) (hi : a.toNat ≤ 0xb2008) :
      t.getMem a = s.getMem a := by
    apply q.frame
    · unfold LeafPoly.OutsideCoeffs LeafPoly.OutsideAnswers
      exact ⟨by omega, by omega⟩
    · unfold OutsideLeaves OutsideLoop Outside
      exact ⟨⟨⟨by omega, fun _ => ⟨by omega, by omega⟩⟩, by omega⟩, by omega⟩
  exact ⟨f _ (by decide) (by decide), f _ (by decide) (by decide),
    q.regs _ (by decide), q.regs _ (by decide)⟩

/-- Re-establish the full invariant required by the next PRF group. -/
theorem Group.ready (q : Group m h s t g)
    (entry : TreeLeaf.Coefficients (prologue m) s g answers) (hg : g < 34) :
    TreeLeaf.Ready (prologue m) t (g+1) := by
  obtain ⟨pc, dst, leaf⟩ := q.next hg
  have groupPC : m.group = prologue m + 28 := by cases m <;> rfl
  exact ⟨pc.trans groupPC, dst, leaf, q.ports.mode, q.ports.input, q.ports.len,
    q.ports.radix, q.tree.trans entry.tree⟩

/-- After a full group, execute the next PRF and its coefficient
conversion all the way to the next group's first leaf. -/
theorem Group.next_prf (q : Group m h s t g)
    (entry : TreeLeaf.Coefficients (prologue m) s g answers)
    (hg : g < 34) (sk : TreeLeaf.Seed s seed) :
    SimRun m.image t (TreeLeaf.queries seed (g+1)) (throughCost (g+1)).steps (fun v as k =>
      ∃ u, TreeLeaf.Coefficients (prologue m) u (g+1) as ∧ TreeLeaf.Preserved t u (g+1) ∧
        Converted m u v (g+1) ∧ k = throughCost (g+1)) :=
  through (q.ready entry hg) (by omega) (q.keep_seed sk)

end Alias29.U2752.LeafAll
