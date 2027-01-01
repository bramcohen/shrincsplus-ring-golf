import SignLogHT3WalkRecords2752
import Top2752ScanRep
import SignTopTokens

/-! Statement and proofs; built by the lead before landing.

If every nonroot frame is represented by a node of its list, joins below 412 and tips with at most five records from 412, then every whole record has a value below the radix and every tip record has a nonce below five. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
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

theorem occupied_values_of_nodes {t : MachineState}
    (es : Nat → List Alias29.U2752.Top.Ent) (c : Nat → Nat)
    (joins : ∀ j, 2 ≤ j → j < 412 →
      Alias29.U2752.Top.Mem.Node t j (es j) (Alias29.U2752.Top.Mem.joinLR j) (c j))
    (tips : ∀ j, 412 ≤ j → j < 824 →
      Alias29.U2752.Top.Mem.Node t j (es j) Alias29.U2752.Top.Mem.tipLR (c j) ∧ c j ≤ 5) :
    ∀ j : ℕ, 2 ≤ j → j < 824 → ∀ p, InList t j p →
      (Alias29.U2752.Signer.TopTokens.child (t.getMem p) (t.getMem (p+8))).toNat < 131 * 2^120 ∧
      (412 ≤ j → (extractWord32 (t.getMem (p+16)) 0).toNat < 5) := by
  intro j lo hi p inl
  have value (lr : Nat → Alias29.U2752.Top.Ent → Nat × Nat)
      (node : Alias29.U2752.Top.Mem.Node t j (es j) lr (c j))
      (i : Nat) (h : i < (es j).length) (hp : p = Alias29.U2752.Top.Mem.slotAt j i) :
      (Alias29.U2752.Signer.TopTokens.child (t.getMem p) (t.getMem (p+8))).toNat < 131 * 2^120 := by
    have slot := node.slots i h
    have merkle : InMerkle (es j)[i].v := node.small _ (List.getElem_mem h)
    have bound : (es j)[i].v.toNat < 131 * 2^120 := merkle
    rw [hp, slot.lo, slot.hi, Alias29.U2752.Signer.TopTokens.child_eq (lt_trans bound (by decide))]
    exact bound
  by_cases tip : 412 ≤ j
  · obtain ⟨node, five⟩ := tips j tip hi
    obtain ⟨i, h, hp⟩ := inList_slot_p inl node
    refine ⟨value _ node i h hp, fun _ => ?_⟩
    have slot := (node.slots i h).left
    have room := node.bound
    unfold Alias29.U2752.Top.Mem.half Alias29.U2752.Top.Mem.tipLR at slot
    rw [hp]
    omega
  · have node := joins j lo (by omega)
    obtain ⟨i, h, hp⟩ := inList_slot_p inl node
    exact ⟨value _ node i h hp, fun d => absurd d tip⟩

#print axioms occupied_values_of_nodes
end Alias29.U2752.SignerLog.HT3Walk
