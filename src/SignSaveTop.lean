import SignSaveTopStep

/-! Honest startup on a successful HT3 return. The source records may be
scattered. The invariant tracks the original addresses between the copy
cursor and the next child pair, and the relocated records behind it. -/

namespace Alias29.U2752.Signer.SaveTop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 800000

/-- Source records selected by the top tree. Index 1 is the implicit root.
There are no preconditions on the scratch area receiving the copy. -/
structure Selected (s : MachineState) (src : Nat → Word) : Prop where
  left : s.getReg .x17 = src 2
  right : s.getReg .x18 = src 3
  valid : ∀ i, 2 ≤ i → i < 824 → Source (src i)
  children : ∀ i, 2 ≤ i → i < 412 →
    ptr (s.getMem (src i + 16)) 0 = src (2*i) ∧
    ptr (s.getMem (src i + 16)) 1 = src (2*i+1)

/-- A saved node contains its original 128 bits. Its third doubleword
contains two relocated child addresses or the original leaf metadata. -/
structure Saved (s t : MachineState) (src : Nat → Word) (i : Nat) : Prop where
  low : t.getMem (slot i) = s.getMem (src i)
  high : t.getMem (slot i + 8) = s.getMem (src i + 8)
  links : i < 412 →
    ptr (t.getMem (slot i + 16)) 0 = slot (2*i) ∧
    ptr (t.getMem (slot i + 16)) 1 = slot (2*i+1)
  leaf : 412 ≤ i → t.getMem (slot i + 16) = s.getMem (src i + 16)

def Frame (s t : MachineState) : Prop :=
  ∀ a : Word, a.toNat < 0x50040 ∨ 0x56700 ≤ a.toNat → t.getMem a = s.getMem a

private structure Cursor (s t : MachineState) (src : Nat → Word) (i : Nat) : Prop where
  pc : t.pc = if i < 824 then 0x1028 else 0x107c
  base : t.getReg .x3 = 0x50000
  index : t.getReg .x4 = BitVec.ofNat 64 i
  regs : RegsPreserved touched s t
  frame : Frame s t
  saved : ∀ j, 2 ≤ j → j < i → Saved s t src j
  pending : ∀ j, i ≤ j → j < 2*i → j < 824 → ptr (t.getMem (slot j)) 0 = src j

variable {s t u : MachineState} {src : Nat → Word} {i : Nat}

private theorem begin_copy (pc : s.pc = 0x1018) (tree : Selected s src) :
    ∃ t, Steps image s 4 4 t ∧ Cursor s t src 2 := by
  let t := seed.res.toState s
  have mem (a : Word) : t.getMem a =
      if a = slot 3 then replaceWord32 (s.getMem (slot 3)) 0 (extractWord32 (s.getReg .x18) 0)
      else if a = slot 2 then replaceWord32 (s.getMem (slot 2)) 0 (extractWord32 (s.getReg .x17) 0)
      else s.getMem a := rfl
  refine ⟨t, symRun_sound seed seed_at s pc (by trivial), rfl, rfl, rfl,
    SymState.regsPreserved (st := seed.res.st) (by decide) s _, ?_, ?_, ?_⟩
  · intro a ha
    rw [mem, if_neg (by rintro rfl; revert ha; decide), if_neg (by rintro rfl; revert ha; decide)]
  · intro j hj h
    omega
  · intro j hj h _
    have bound := (tree.valid j hj (by omega)).hi
    unfold MEMORY_BYTES at bound
    have fit : (src j).toNat < 2^32 := by omega
    rcases (show j = 2 ∨ j = 3 by omega) with rfl | rfl
    · rw [mem, if_neg (by decide), if_pos rfl, ptr_splice, tree.left, ptr_addr fit]
    · rw [mem, if_pos rfl, ptr_splice, tree.right, ptr_addr fit]

private theorem slot8 (hi : i < 824) : (slot i + 8).toNat = 327680 + 32*i + 8 := by
  simp [BitVec.toNat_add, slot_nat hi]
  omega

private theorem slot16 (hi : i < 824) : (slot i + 16).toNat = 327680 + 32*i + 16 := by
  simp [BitVec.toNat_add, slot_nat hi]
  omega

private theorem step_frame (lo : 2 ≤ i) (hi : i < 824) (v : Visit t u i (src i)) :
    Frame t u := by
  intro a ha
  have h0 := slot_nat hi
  have h8 := slot8 hi
  have h16 := slot16 hi
  apply v.frame
  · exact ne_of_apply_ne BitVec.toNat (by omega)
  · exact ne_of_apply_ne BitVec.toNat (by omega)
  · exact ne_of_apply_ne BitVec.toNat (by omega)
  · intro h
    have hl := slot_nat (show 2*i < 824 by omega)
    have hr := slot_nat (show 2*i+1 < 824 by omega)
    constructor <;> apply ne_of_apply_ne BitVec.toNat <;> omega

private theorem step_saved (hi : i < 824) (cur : Cursor s t src i)
    (v : Visit t u i (src i)) {j : Nat} (lo : 2 ≤ j) (old : j < i) :
    Saved s u src j := by
  have h0 := slot_nat hi
  have h8 := slot8 hi
  have h16 := slot16 hi
  have hj : j < 824 := by omega
  have keep (a : Word) (ha : a.toNat < 327680 + 32*i) : u.getMem a = t.getMem a := by
    apply v.frame
    · exact ne_of_apply_ne BitVec.toNat (by omega)
    · exact ne_of_apply_ne BitVec.toNat (by omega)
    · exact ne_of_apply_ne BitVec.toNat (by omega)
    · intro h
      have hl := slot_nat (show 2*i < 824 by omega)
      have hr := slot_nat (show 2*i+1 < 824 by omega)
      constructor <;> apply ne_of_apply_ne BitVec.toNat <;> omega
  have done := cur.saved j lo old
  constructor
  · rw [keep _ (by rw [slot_nat hj]; omega), done.low]
  · rw [keep _ (by rw [slot8 hj]; omega), done.high]
  · rw [keep _ (by rw [slot16 hj]; omega)]
    exact done.links
  · rw [keep _ (by rw [slot16 hj]; omega)]
    exact done.leaf

private theorem step_cursor (tree : Selected s src) (lo : 2 ≤ i) (hi : i < 824)
    (cur : Cursor s t src i) (v : Visit t u i (src i)) : Cursor s u src (i+1) := by
  have h := tree.valid i lo hi
  have h0 := h.lo
  have hb := h.hi
  unfold MEMORY_BYTES at hb
  have origin := cur.frame (src i) (.inr (by omega))
  have origin8 : t.getMem (src i + 8) = s.getMem (src i + 8) := by
    apply cur.frame
    right
    simp [BitVec.toNat_add]
    omega
  have origin16 : t.getMem (src i + 16) = s.getMem (src i + 16) := by
    apply cur.frame
    right
    simp [BitVec.toNat_add]
    omega
  have frame := step_frame lo hi v
  refine ⟨v.pc, v.base, v.index, fun r hr => (v.regs r hr).trans (cur.regs r hr),
    fun a ha => (frame a ha).trans (cur.frame a ha), ?_, ?_⟩
  · intro j lj hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with old | rfl
    · exact step_saved hi cur v lj old
    exact ⟨v.low.trans origin, v.high.trans origin8,
      fun internal => ⟨(v.node internal).left, (v.node internal).right⟩,
      fun leaf => (v.leaf leaf).trans origin16⟩
  · intro j lj hj bound
    by_cases old : j < 2*i
    · have hslot := slot_nat hi
      have h8 := slot8 hi
      have h16 := slot16 hi
      have hj' := slot_nat bound
      have same : u.getMem (slot j) = t.getMem (slot j) := by
        apply v.frame
        · exact ne_of_apply_ne BitVec.toNat (by omega)
        · exact ne_of_apply_ne BitVec.toNat (by omega)
        · exact ne_of_apply_ne BitVec.toNat (by omega)
        · intro branch
          have hl := slot_nat (show 2*i < 824 by omega)
          have hr := slot_nat (show 2*i+1 < 824 by omega)
          constructor <;> apply ne_of_apply_ne BitVec.toNat <;> omega
      rw [same, cur.pending j (by omega) old bound]
    · have branch : i < 412 := by omega
      have new := v.node branch
      rw [origin16] at new
      have pair := tree.children i lo branch
      rcases (show j = 2*i ∨ j = 2*i+1 by omega) with rfl | rfl
      · exact new.queuedLeft.trans pair.1
      · exact new.queuedRight.trans pair.2

private def spent (n : Nat) := 4 + 14*n + 7*min n 410

private theorem prefix_run (pc : s.pc = 0x1018) (tree : Selected s src)
    (n : Nat) (hn : n ≤ 822) :
    ∃ t, Steps image s (spent n) (spent n) t ∧ Cursor s t src (n+2) := by
  induction n with
  | zero => exact begin_copy pc tree
  | succ n ih =>
    obtain ⟨t, run, cur⟩ := ih (by omega)
    have lo : 2 ≤ n+2 := by omega
    have hi : n+2 < 824 := by omega
    obtain ⟨u, more, v⟩ := visit (cur.pc.trans (if_pos hi)) cur.base cur.index lo hi
      (cur.pending (n+2) le_rfl (by omega) hi) (tree.valid _ lo hi)
    have total : spent (n+1) = spent n + cost (n+2) := by
      unfold spent cost
      split <;> omega
    rw [total]
    exact ⟨u, run.trans more, step_cursor tree lo hi cur v⟩

/-- Entry to token arithmetic, including all memory read by the two
token calls and the relocated heap used by subsequent tree openings. -/
structure Done (s t : MachineState) (src : Nat → Word) : Prop where
  pc : t.pc = 0x107c
  state : t.getReg .x2 = s.getReg .x2
  base : t.getReg .x3 = 0x50000
  index : t.getReg .x4 = 824
  regs : RegsPreserved touched s t
  frame : Frame s t
  saved : ∀ i, 2 ≤ i → i < 824 → Saved s t src i

theorem Done.pair (d : Done s t src) :
    t.getMem 327744 = s.getMem (src 2) ∧ t.getMem 327752 = s.getMem (src 2 + 8) ∧
    t.getMem 327776 = s.getMem (src 3) ∧ t.getMem 327784 = s.getMem (src 3 + 8) := by
  have left := d.saved 2 (by decide) (by decide)
  have right := d.saved 3 (by decide) (by decide)
  exact ⟨left.low, left.high, right.low, right.high⟩

/-- Four setup instructions, 410 internal visits of 21 instructions,
and 412 leaf visits of 14 instructions, each taking one cycle. -/
theorem run (pc : s.pc = 0x1018) (tree : Selected s src) :
    ∃ t, Steps image s 14382 14382 t ∧ Done s t src := by
  obtain ⟨t, steps, cur⟩ := prefix_run pc tree 822 le_rfl
  exact ⟨t, steps, cur.pc, cur.regs .x2 (by decide), cur.base, cur.index, cur.regs,
    cur.frame, cur.saved⟩

/-- Follow the selected tree in the original memory. Indices 0 and 1
have no corresponding records and are never read by the copy. -/
def source (s : MachineState) (i : Nat) : Word :=
  if i < 4 then
    if i = 2 then s.getReg .x17 else if i = 3 then s.getReg .x18 else 0
  else ptr (s.getMem (source s (i/2) + 16)) (i%2)
termination_by i
decreasing_by omega

theorem selected (bounds : ∀ j, 2 ≤ j → j < 824 → Source (source s j)) :
    Selected s (source s) := by
  refine ⟨by rw [source]; rfl, by rw [source]; rfl, bounds, ?_⟩
  intro j lo _
  constructor
  · conv_rhs => rw [source, if_neg (by omega), show 2*j/2 = j by omega,
      show 2*j%2 = 0 by omega]
  · conv_rhs => rw [source, if_neg (by omega), show (2*j+1)/2 = j by omega,
      show (2*j+1)%2 = 1 by omega]

/-- With the source heap read directly from x17 and x18, the only
remaining data premise is that each visited source can be read in
the tree scratch region. -/
theorem run_from_tree (pc : s.pc = 0x1018)
    (bounds : ∀ j, 2 ≤ j → j < 824 → Source (source s j)) :
    ∃ t, Steps image s 14382 14382 t ∧ Done s t (source s) ∧
      t.getMem 327744 = s.getMem (s.getReg .x17) ∧
      t.getMem 327752 = s.getMem (s.getReg .x17 + 8) ∧
      t.getMem 327776 = s.getMem (s.getReg .x18) ∧
      t.getMem 327784 = s.getMem (s.getReg .x18 + 8) := by
  have tree := selected bounds
  obtain ⟨t, steps, done⟩ := run pc tree
  refine ⟨t, steps, done, ?_⟩
  rw [tree.left, tree.right]
  exact done.pair

end Alias29.U2752.Signer.SaveTop
