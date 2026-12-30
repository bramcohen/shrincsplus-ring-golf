import SignLogHT3WalkRecords2752
import Top2752ScanRep

/-! Statement and proofs; built by the lead before landing.

If every nonroot frame is represented by a node of its list and the child indices of every join entry are in range, the record pointers of every join lead to records of the children's current lists. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false

private theorem inList_slot_p {s : MachineState} {j : Nat} {p : Word} {es : List Alias29.U2752.Top.Ent}
    {lr : Nat → Alias29.U2752.Top.Ent → Nat × Nat} {c : Nat}
    (inl : InList s j p) (node : Alias29.U2752.Top.Mem.Node s j es lr c) :
    ∃ i, i < es.length ∧ p = Alias29.U2752.Top.Mem.slotAt j i := by
  have h0 : Alias29.U2752.Top.Mem.frameAt j 0 = frame j := by
    simp [Alias29.U2752.Top.Mem.frameAt, frame, Alias29.U2752.HT3.Frames.addr,
      Alias29.U2752.HT3.Frames.w]
  have hs : listStart s j = Alias29.U2752.Top.Mem.startOf s j := by
    simp only [listStart, Alias29.U2752.Top.Mem.startOf, Alias29.U2752.Top.Mem.half, h0]
  have he : listEnd s j = Alias29.U2752.Top.Mem.endOf s j := by
    simp only [listEnd, Alias29.U2752.Top.Mem.endOf, Alias29.U2752.Top.Mem.half, h0]
  obtain ⟨i, hp, hle⟩ := inl
  have st := node.start
  have fi := node.finish
  rw [hs] at hp hle
  rw [he] at hle
  refine ⟨i, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [Alias29.U2752.Top.Mem.slotAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := p.isLt; omega)]
  omega

private theorem slot_inList_p {s : MachineState} {j i c : Nat} {es : List Alias29.U2752.Top.Ent}
    {lr : Nat → Alias29.U2752.Top.Ent → Nat × Nat}
    (node : Alias29.U2752.Top.Mem.Node s j es lr c) (h : i < es.length) :
    InList s j (Alias29.U2752.Top.Mem.slotAt j i) := by
  have h0 : Alias29.U2752.Top.Mem.frameAt j 0 = frame j := by
    simp [Alias29.U2752.Top.Mem.frameAt, frame, Alias29.U2752.HT3.Frames.addr,
      Alias29.U2752.HT3.Frames.w]
  have hs : listStart s j = Alias29.U2752.Top.Mem.startOf s j := by
    simp only [listStart, Alias29.U2752.Top.Mem.startOf, Alias29.U2752.Top.Mem.half, h0]
  have he : listEnd s j = Alias29.U2752.Top.Mem.endOf s j := by
    simp only [listEnd, Alias29.U2752.Top.Mem.endOf, Alias29.U2752.Top.Mem.half, h0]
  have small : Alias29.U2752.Top.Mem.endOf s j < 2^32 := by
    unfold Alias29.U2752.Top.Mem.endOf Alias29.U2752.Top.Mem.half
    exact BitVec.isLt _
  have st := node.start
  have fi := node.finish
  refine ⟨i, ?_, ?_⟩
  · rw [Alias29.U2752.Top.Mem.slotAt, BitVec.toNat_ofNat, hs, st,
      Nat.mod_eq_of_lt (by omega)]
  · rw [hs, he]
    omega

private theorem join_ptr_p {s : MachineState} {j i c : Nat} {es : List Alias29.U2752.Top.Ent}
    (node : Alias29.U2752.Top.Mem.Node s j es (Alias29.U2752.Top.Mem.joinLR j) c)
    (h : i < es.length) (b : Nat) (hb : b < 2) :
    Alias29.U2752.Signer.SaveTop.ptr (s.getMem (Alias29.U2752.Top.Mem.slotAt j i + 16)) b =
      Alias29.U2752.Top.Mem.slotAt (2*j+b) (if b = 0 then (es[i]'h).li else (es[i]'h).ri) := by
  have slot := node.slots i h
  apply BitVec.eq_of_toNat_eq
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · have l := slot.left
    unfold Alias29.U2752.Top.Mem.half Alias29.U2752.Top.Mem.joinLR at l
    simp only [if_true]
    rw [Alias29.U2752.Signer.SaveTop.ptr, BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide)]
    exact l
  · have r := slot.right
    unfold Alias29.U2752.Top.Mem.half Alias29.U2752.Top.Mem.joinLR at r
    simp only [show (1:Nat) ≠ 0 by decide, if_false]
    rw [Alias29.U2752.Signer.SaveTop.ptr, BitVec.zeroExtend, BitVec.toNat_setWidth_of_le (by decide)]
    exact r

theorem records_of_nodes {t : MachineState}
    (es : Nat → List Alias29.U2752.Top.Ent) (c : Nat → Nat)
    (joins : ∀ j, 2 ≤ j → j < 412 →
      Alias29.U2752.Top.Mem.Node t j (es j) (Alias29.U2752.Top.Mem.joinLR j) (c j))
    (tips : ∀ j, 412 ≤ j → j < 824 →
      ∃ lr, Alias29.U2752.Top.Mem.Node t j (es j) lr (c j))
    (inside : ∀ j, 2 ≤ j → j < 412 → ∀ e ∈ es j,
      e.li < (es (2*j)).length ∧ e.ri < (es (2*j+1)).length) :
    Records t := by
  intro j lo hi p inl b hb
  have node := joins j lo hi
  obtain ⟨i, h, hp⟩ := inList_slot_p inl node
  have any (k : Nat) (lo : 2 ≤ k) (hk : k < 824) :
      ∃ lr, Alias29.U2752.Top.Mem.Node t k (es k) lr (c k) := by
    by_cases small : k < 412
    · exact ⟨_, joins k lo small⟩
    · exact tips k (by omega) hk
  have ins := inside j lo hi _ (List.getElem_mem h)
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · obtain ⟨lr, child⟩ := any (2*j) (by omega) (by omega)
    rw [hp, join_ptr_p node h 0 (by omega)]
    exact slot_inList_p child ins.1
  · obtain ⟨lr, child⟩ := any (2*j+1) (by omega) (by omega)
    rw [hp, join_ptr_p node h 1 (by omega)]
    exact slot_inList_p child ins.2

#print axioms records_of_nodes
end Alias29.U2752.SignerLog.HT3Walk
