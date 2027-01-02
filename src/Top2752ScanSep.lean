import Top2752ScanHave
import Top2752ScanPair

/-!
# Which words a visit to a subtree may change

Status: proves that the words a visit to a well-formed subtree may write miss the represented
words of every disjoint subtree, the static frame words and the leaf triples; not shown: that the
visit writes only those words (`Top2752ScanNext`).

Definitions.
* `Buf p`: the hash buffer `[0x2000, 0x2060)`. `Area i p`: the START/END and STEP/CUR words of
  frame `i` and the bytes of its list (`capacity i` slots).
* `Touch S p`: `Buf p` or `Area i p` for a node `i` of `S`.
* `Wf S`: tips are frames `412 … 823`, joins `2 … 411` with children `2j` and `2j+1`.
* `Ctx m T`: the HASH ports, x6 = frame 1, x7 = 0, tree word 0, `Static` at every frame and the
  leaf triples of `T` at every tip.

Statements.
* `foot_touch`: if no node of `S'` is a node of `S`, no word of `Foot S'` is in `Touch S`, so
  `rep_keep` moves `Rep` of `S'` across any change confined to `Touch S`.
* `static_touch`, `leaf_keep`, `Ctx.keep`: `Ctx` survives any change confined to `Touch S` that
  keeps the ports, x6, x7 and the tree word.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

private theorem facts : ∀ i, i < 824 → 0xc0000 ≤ (lists i).toNat ∧
    (lists i).toNat % 8 = 0 ∧ (lists i).toNat + 32 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

private theorem lists_next : ∀ i, i < 823 →
    (lists i).toNat + 32 * HT3.Frames.capacity i ≤ (lists (i + 1)).toNat := by
  decide +kernel

theorem lists_mono {i i' : Nat} (h : i < i') (h' : i' < 824) :
    (lists i).toNat + 32 * HT3.Frames.capacity i ≤ (lists i').toNat := by
  induction i', h using Nat.le_induction with
  | base => exact lists_next i (by omega)
  | succ n hn ih =>
    have a := ih (by omega)
    have b := lists_next n (by omega)
    omega

def Buf (p : Word) : Prop := 0x2000 ≤ p.toNat ∧ p.toNat < 0x2060

def Area (i : Nat) (p : Word) : Prop :=
  p = addr i ∨ p = frameAt i 24 ∨
    ((lists i).toNat ≤ p.toNat ∧ p.toNat < (lists i).toNat + 32 * HT3.Frames.capacity i)

def Touch (S : Shape) (p : Word) : Prop := Buf p ∨ ∃ i ∈ S.nodes, Area i p

def _root_.Alias29.U2752.Top.Shape.top : Shape → Nat
  | .tip j => j
  | .join j _ _ => j

def Wf : Shape → Prop
  | .tip j => 412 ≤ j ∧ j < 824
  | .join j l r => 2 ≤ j ∧ j < 412 ∧ l.top = 2 * j ∧ r.top = 2 * j + 1 ∧ Wf l ∧ Wf r

theorem wf_nodes : ∀ (S : Shape), Wf S → ∀ i ∈ S.nodes, 2 ≤ i ∧ i < 824
  | .tip j, w, i, h => by
    rw [Shape.nodes, List.mem_singleton] at h; subst h; exact ⟨by have := w.1; omega, w.2⟩
  | .join j l r, w, i, h => by
    rw [Shape.nodes, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · exact ⟨w.1, by have := w.2.1; omega⟩
    · exact wf_nodes l w.2.2.2.2.1 i h
    · exact wf_nodes r w.2.2.2.2.2 i h

theorem frame_nat {i off : Nat} (hi : i < 824) (ho : off < 64) :
    (frameAt i off).toNat = 0x92000 + 64 * i + off := by
  rw [frameAt, BitVec.toNat_add, HT3.Frames.addr_nat (by omega), BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : off < 2^64), Nat.mod_eq_of_lt (by omega)]

theorem addr_nat' {i : Nat} (hi : i < 824) : (addr i).toNat = 0x92000 + 64 * i :=
  HT3.Frames.addr_nat (by omega)

/-- A word outside the frames and lists. -/
theorem low_touch {S : Shape} (w : Wf S) {p : Word} (lo : 0x2060 ≤ p.toNat)
    (hi : p.toNat < 0x92000) : ¬ Touch S p := by
  rintro (⟨-, b⟩ | ⟨i, hi', a⟩)
  · omega
  · obtain ⟨-, i2⟩ := wf_nodes S w i hi'
    obtain ⟨L1, -, -⟩ := facts i i2
    rcases a with rfl | rfl | ⟨a1, -⟩
    · rw [addr_nat' i2] at hi; omega
    · rw [frame_nat i2 (by decide)] at hi; omega
    · omega

/-- The static words of a frame. -/
theorem static_touch {S : Shape} (w : Wf S) {j off : Nat} (hj : j < 824)
    (ho : off ∈ [8, 16, 32, 40]) : ¬ Touch S (frameAt j off) := by
  have o : off = 8 ∨ off = 16 ∨ off = 32 ∨ off = 40 := by simpa using ho
  have fn := frame_nat hj (show off < 64 by omega)
  rintro (⟨-, b⟩ | ⟨i, hi', a⟩)
  · omega
  · obtain ⟨-, i2⟩ := wf_nodes S w i hi'
    obtain ⟨L1, -, -⟩ := facts i i2
    rcases a with e | e | ⟨a1, -⟩
    · have := congrArg BitVec.toNat e; rw [fn, addr_nat' i2] at this; omega
    · have := congrArg BitVec.toNat e; rw [fn, frame_nat i2 (by decide)] at this; omega
    · omega

theorem own_area {i i' c : Nat} (hi : i < 824) (hi' : i' < 824) (ne : i ≠ i')
    (hc : c ≤ HT3.Frames.capacity i) {p : Word} (h : Own i c p) : ¬ Area i' p ∧ ¬ Buf p := by
  obtain ⟨L1, -, L3⟩ := facts i hi
  obtain ⟨L1', -, L3'⟩ := facts i' hi'
  rcases h with rfl | rfl | ⟨n, hn, k, hk, rfl⟩
  · rw [frame0'' i]
    refine ⟨?_, fun b => by have := b.1; rw [addr_nat' hi] at this; have := b.2; rw [addr_nat' hi] at this; omega⟩
    rintro (e | e | ⟨a1, -⟩)
    · have := congrArg BitVec.toNat e; rw [addr_nat' hi, addr_nat' hi'] at this; omega
    · have := congrArg BitVec.toNat e; rw [addr_nat' hi, frame_nat hi' (by decide)] at this; omega
    · rw [addr_nat' hi] at a1; omega
  · have fn := frame_nat hi (show 24 < 64 by decide)
    refine ⟨?_, fun b => by have := b.2; omega⟩
    rintro (e | e | ⟨a1, -⟩)
    · have := congrArg BitVec.toNat e; rw [fn, addr_nat' hi'] at this; omega
    · have := congrArg BitVec.toNat e; rw [fn, frame_nat hi' (by decide)] at this; omega
    · omega
  · have sn := slot_nat (j := i) (i := n) (d := 8 * k) (by omega) (by omega)
    refine ⟨?_, fun b => by have := b.2; omega⟩
    rintro (e | e | ⟨a1, a2⟩)
    · have := congrArg BitVec.toNat e; rw [sn, addr_nat' hi'] at this; omega
    · have := congrArg BitVec.toNat e; rw [sn, frame_nat hi' (by decide)] at this; omega
    · rw [sn] at a1 a2
      rcases Nat.lt_or_gt_of_ne ne with lt | gt
      · have := lists_mono lt hi'; omega
      · have := lists_mono gt hi; omega
where frame0'' (i : Nat) : frameAt i 0 = addr i := by simp [frameAt]

theorem cap_tip {j : Nat} (h : 412 ≤ j) : HT3.Frames.capacity j = 5 := by
  rw [capacity_eq (by omega), Uniform2752.Top.cap, if_neg (by omega)]

theorem foot_touch {S : Shape} (w : Wf S) :
    ∀ (S' : Shape), Wf S' → (∀ i ∈ S'.nodes, i ∉ S.nodes) → ∀ p, Foot S' p → ¬ Touch S p
  | .tip j, w', d, p, h => by
    have ne : ∀ i ∈ S.nodes, j ≠ i := fun i hi e => d j (List.mem_singleton_self j) (e ▸ hi)
    rintro (b | ⟨i, hi, a⟩)
    · exact (own_area w'.2 (show 0 < 824 by decide) (by have := w'.1; omega) (by rw [cap_tip w'.1]) h).2 b
    · exact (own_area w'.2 (wf_nodes S w i hi).2 (ne i hi) (by rw [cap_tip w'.1]) h).1 a
  | .join j l r, w', d, p, h => by
    rcases h with h | h | h
    · have ne : ∀ i ∈ S.nodes, j ≠ i := fun i hi e => d j List.mem_cons_self (e ▸ hi)
      have hc : capAt j ≤ HT3.Frames.capacity j := by rw [capacity_eq w'.1]; exact le_rfl
      rintro (b | ⟨i, hi, a⟩)
      · exact (own_area (by have := w'.2.1; omega) (show 0 < 824 by decide) (by have := w'.1; omega) hc h).2 b
      · exact (own_area (by have := w'.2.1; omega) (wf_nodes S w i hi).2 (ne i hi) hc h).1 a
    · exact foot_touch w l w'.2.2.2.2.1
        (fun i hi => d i (List.mem_cons_of_mem _ (List.mem_append_left _ hi))) p h
    · exact foot_touch w r w'.2.2.2.2.2
        (fun i hi => d i (List.mem_cons_of_mem _ (List.mem_append_right _ hi))) p h

theorem rep_keep {S S' : Shape} (w : Wf S) (w' : Wf S') (d : ∀ i ∈ S'.nodes, i ∉ S.nodes)
    {m m' : MachineState} (same : ∀ p, ¬ Touch S p → m'.getMem p = m.getMem p) {st : St}
    (h : Rep m S' st) : Rep m' S' st :=
  Rep.congr S' st (fun p hp => same p (foot_touch w S' w' d p hp)) h

theorem leaf_keep {m m' : MachineState} {f : Nat} {xs : FieldTree.Node × FieldTree.Node × FieldTree.Node}
    (hf : f < 412) (same : ∀ p : Word, 0x2060 ≤ p.toNat → p.toNat < 0x92000 → m'.getMem p = m.getMem p)
    (h : Signer.HT3Marks.Triple m f xs) : Signer.HT3Marks.Triple m' f xs := by
  have nat (k : Nat) (hk : k < 72) :
      (LeafMark.triples f + BitVec.ofNat 64 k).toNat = 0x80000 + 72 * f + k := by
    rw [LeafMark.triples, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 0x80000 + 72 * f < 2^64), Nat.mod_eq_of_lt (by omega : k < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  have sm (k : Nat) (hk : k < 72) : m'.getMem (LeafMark.triples f + BitVec.ofNat 64 k) =
      m.getMem (LeafMark.triples f + BitVec.ofNat 64 k) :=
    same _ (by rw [nat k hk]; omega) (by rw [nat k hk]; omega)
  have e0 : LeafMark.triples f = LeafMark.triples f + BitVec.ofNat 64 0 := by simp
  have ab (a b : Nat) : LeafMark.triples f + BitVec.ofNat 64 a + BitVec.ofNat 64 b =
      LeafMark.triples f + BitVec.ofNat 64 (a + b) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]
  unfold Signer.HT3Marks.Triple FieldTree.NodeAt at *
  obtain ⟨⟨a1, a2, a3⟩, ⟨b1, b2, b3⟩, ⟨c1, c2, c3⟩⟩ := h
  have t24 : LeafMark.triples f + 24 = LeafMark.triples f + BitVec.ofNat 64 24 := rfl
  have t48 : LeafMark.triples f + 48 = LeafMark.triples f + BitVec.ofNat 64 48 := rfl
  simp only [t24, t48, ab] at b2 b3 c2 c3 ⊢
  have s0 := sm 0 (by decide)
  rw [← e0] at s0
  exact ⟨⟨s0.trans a1, (sm 8 (by decide)).trans a2, (sm 16 (by decide)).trans a3⟩,
    ⟨(sm 24 (by decide)).trans b1, (sm _ (by decide)).trans b2, (sm _ (by decide)).trans b3⟩,
    ⟨(sm 48 (by decide)).trans c1, (sm _ (by decide)).trans c2, (sm _ (by decide)).trans c3⟩⟩

/-- The machine facts every visit needs and keeps. -/
structure Ctx (m : MachineState) (T : List (FieldTree.Node × FieldTree.Node × FieldTree.Node)) :
    Prop where
  ports : TopHash.Ports m
  root : m.getReg .x6 = addr 1
  mode : m.getReg .x7 = 0
  tree : m.getMem 0x2008 = 0
  statics : ∀ i, 1 ≤ i → i < 824 → Static m i
  leaves : ∀ j, 412 ≤ j → j < 824 →
    Signer.HT3Marks.Triple m (leafOf j) (T.getD (leafOf j) default)

/-- The registers a visit may change. -/
def visitRegs : List Reg := tipRegs ++ TopSeek.scratch

theorem Ctx.keep {m m' : MachineState} {T : List (FieldTree.Node × FieldTree.Node × FieldTree.Node)}
    {S : Shape} (w : Wf S) (h : Ctx m T) (regs : RegsPreserved visitRegs m m')
    (same : ∀ p, ¬ Touch S p → m'.getMem p = m.getMem p) (tree : m'.getMem 0x2008 = 0) :
    Ctx m' T := by
  have r (x : Reg) (hx : x ∉ visitRegs) : m'.getReg x = m.getReg x := regs x hx
  refine ⟨⟨(r _ (by decide)).trans h.ports.mode, (r _ (by decide)).trans h.ports.src,
      (r _ (by decide)).trans h.ports.bytes, (r _ (by decide)).trans h.ports.dst,
      (r _ (by decide)).trans h.ports.radix⟩,
    (r _ (by decide)).trans h.root, (r _ (by decide)).trans h.mode, tree,
    fun i h1 h2 => static_congr (fun off ho => same _ (static_touch w h2 ho)) (h.statics i h1 h2),
    fun j h1 h2 => leaf_keep (by unfold leafOf; split <;> omega)
      (fun p lo hi => same p (low_touch w lo hi)) (h.leaves j h1 h2)⟩

end Alias29.U2752.Top.Mem
