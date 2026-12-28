import Top2752ScanLoopW
import Top2752ScanUseModel
import Top2752ScanTipEnd
import TopBatchNextFull

/-!
# The combine of a join in recovery mode: layout and correspondences

Status: proves that the frames of a join and its children give the combine loop's layout, data
and output invariants (`TopBatch.Next`), and that its label and old-pair tests are the model's
`agree` and index tests; not shown: the loop itself.

Definitions.
* `gP P r m n`: the combine layout of join `P` (`TopBatch.Next.Layout`): frame `P`, its records
  from `lists P` with `r` complete, output at `outAt P` of capacity `capacity P`, the left child's
  `m` and the right child's `n` output pointers.
* `ptrP P k` = `lists P + 32·k`, the address of record `k` of frame `P`.
* `itemsOf m P O`: the pointers of the indices `O` with their TWIN words in `m`.
* `Kid m j es lr c U`: child frame `j` holds `es` (`Node`, `c ≤ 2·capacity j`), its OUT is
  `outAt j`, its USED is `outAt j + 4·|U|`, and its output lists the records `U`, all below `|es|`
  and at most `capacity j` of them.
* `Head m P r`: the words of frame `P` read by the combine: COMPLETE = `lists P + 32·r`,
  OUT = `outAt P`, STOP = `outAt P + 4·capacity P` and LEFT = frame `2P`.
* `SmallLR F`: every entry of `F` has child indices below `2^32`.

Statements, for `2 ≤ P < 412`.
* `data_of`, `entries_of`: the frames give `Data (gP …)` and `Entries` of `itemsOf`.
* `survivors_of`: the survivors of `itemsOf m P O` are `(loneB es O).map (ptrP P)`.
* `label_iff`: the label words of row `i` and column `j` are equal iff the model's `agree` holds
  for `Lu[i]` and `Ru[j]`.
* `agrees_iff`: the old-pair test at record `k` of `F` holds iff `F[k]` has indices `Lu[i]`,
  `Ru[j]`.
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images
open Alias29.U2752.HT3.Frames (addr lists)
set_option autoImplicit false

/-! ### The layout -/

private theorem lay : ∀ P, P < 412 →
    (lists P).toNat + 64 * HT3.Frames.capacity P ≤ outAt P ∧
    outAt P + 4 * HT3.Frames.capacity P ≤ outAt (2 * P) ∧
    outAt P + 4 * HT3.Frames.capacity P ≤ outAt (2 * P + 1) := by
  decide +kernel

theorem out_eq : ∀ i, i < 824 → outAt i = (lists i).toNat + 64 * HT3.Frames.capacity i := by
  decide +kernel

theorem out_kids : ∀ P, P < 412 →
    outAt P + 4 * HT3.Frames.capacity P ≤ (lists (2 * P)).toNat := by
  decide +kernel

theorem lay_facts {P : Nat} (hP2 : P < 412) :
    (lists P).toNat % 8 = 0 ∧ 0xc0000 ≤ (lists P).toNat ∧
    (lists P).toNat + 64 * HT3.Frames.capacity P ≤ outAt P ∧ outAt P % 4 = 0 ∧
    outAt P + 4 * HT3.Frames.capacity P ≤ outAt (2 * P) ∧
    outAt P + 4 * HT3.Frames.capacity P ≤ outAt (2 * P + 1) ∧
    outAt (2 * P) % 4 = 0 ∧ outAt (2 * P) + 4 * HT3.Frames.capacity (2 * P) ≤ 2^24 ∧
    outAt (2 * P + 1) % 4 = 0 ∧
    outAt (2 * P + 1) + 4 * HT3.Frames.capacity (2 * P + 1) ≤ 2^24 := by
  obtain ⟨A1, A2, -, A4, A5⟩ := out_facts P (by omega)
  obtain ⟨-, B2, -, B4, -⟩ := out_facts (2 * P) (by omega)
  obtain ⟨-, C2, -, C4, -⟩ := out_facts (2 * P + 1) (by omega)
  obtain ⟨L1, L2, L3⟩ := lay P hP2
  exact ⟨A1, A5, L1, A2, L2, L3, B2, B4, C2, C4⟩

def gP (P r m n : Nat) (hP : 2 ≤ P) (hP2 : P < 412) (hr : r ≤ 2 * HT3.Frames.capacity P)
    (hm : m ≤ HT3.Frames.capacity (2 * P)) (hn : n ≤ HT3.Frames.capacity (2 * P + 1)) :
    TopBatch.Next.Layout where
  f := 0x92000 + 64 * P
  a := (lists P).toNat
  r := r
  d := outAt P
  cap := HT3.Frames.capacity P
  kids := 0x92000 + 128 * P
  l := outAt (2 * P)
  m := m
  q := outAt (2 * P + 1)
  n := n
  frame := ⟨by omega, by omega, show 0x92000 + 64 * P + 64 ≤ 0x92000 + 128 * P by omega⟩
  children := by
    obtain ⟨-, L2, -⟩ := lay_facts hP2
    exact ⟨show (0x92000 + 128 * P) % 4 = 0 by omega,
      show 0x92000 + 128 * P + 128 ≤ (lists P).toNat by omega⟩
  slots := by
    obtain ⟨L1, -, L3, -⟩ := lay_facts hP2
    exact ⟨show (lists P).toNat % 4 = 0 by omega, show (lists P).toNat + 32 * r ≤ outAt P by omega⟩
  array := by obtain ⟨-, -, -, L4, L5, -, -, L8, -⟩ := lay_facts hP2; exact ⟨L4, by omega⟩
  left := by obtain ⟨-, -, -, -, L5, -, L7, L8, -⟩ := lay_facts hP2; exact ⟨L7, L5, by omega⟩
  right := by obtain ⟨-, -, -, -, -, L6, -, -, L9, L10⟩ := lay_facts hP2; exact ⟨L9, L6, by omega⟩

def ptrP (P k : Nat) : Nat := (lists P).toNat + 32 * k

def itemsOf (m : MachineState) (P : Nat) (O : List Nat) : TopBatch.Items :=
  O.map fun k => (ptrP P k, TopBatch.read m (ptrP P k + 28))

structure Kid (m : MachineState) (j : Nat) (es : List Ent) (lr : Nat → Ent → Nat × Nat) (c : Nat)
    (U : List Nat) : Prop where
  node : Node m j es lr c
  cap : c ≤ 2 * HT3.Frames.capacity j
  out : half m (frameAt j 48) 0 = outAt j
  used : half m (frameAt j 48) 1 = outAt j + 4 * U.length
  list : TopBatch.Output m (outAt j) (U.map (ptrP j))
  idx : ∀ i ∈ U, i < es.length
  size : U.length ≤ HT3.Frames.capacity j

structure Head (m : MachineState) (P r : Nat) : Prop where
  comp : TopBatch.read m (0x92000 + 64 * P + 44) = (lists P).toNat + 32 * r
  out : TopBatch.read m (0x92000 + 64 * P + 48) = outAt P
  stop : TopBatch.read m (0x92000 + 64 * P + 56) = outAt P + 4 * HT3.Frames.capacity P
  left : TopBatch.read m (0x92000 + 64 * P + 16) = 0x92000 + 128 * P

def SmallLR (F : List Ent) : Prop := ∀ e ∈ F, e.li < 2^32 ∧ e.ri < 2^32

/-! ### Reads -/

theorem wideL : ∀ i, i < 824 → (lists i).toNat + 64 * HT3.Frames.capacity i ≤ 2^24 := by
  decide +kernel

theorem out_get {m : MachineState} : ∀ (xs : List Nat) (p i : Nat), TopBatch.Output m p xs →
    (hi : i < xs.length) → TopBatch.read m (p + 4 * i) = xs[i]
  | [], _, _, _, hi => by simp at hi
  | x :: xs, p, 0, h, _ => by simpa using h.1
  | x :: xs, p, i + 1, h, hi => by
    have := out_get xs (p + 4) i h.2 (by simp at hi; omega)
    rw [show p + 4 * (i + 1) = p + 4 + 4 * i by omega, this]
    rfl

theorem read_rec (m : MachineState) {j i off : Nat}
    (hb : (lists j).toNat + 32 * i + 32 ≤ 2^24) (al : (lists j).toNat % 8 = 0) (ho : off < 32)
    (ho8 : off % 8 = 0) (k : Nat) (hk : k < 2) :
    TopBatch.read m ((lists j).toNat + 32 * i + off + 4 * k) =
      half m (slotAt j i + BitVec.ofNat 64 off) k := by
  have e : slotAt j i + BitVec.ofNat 64 off = BitVec.ofNat 64 ((lists j).toNat + 32 * i + off) :=
    BitVec.eq_of_toNat_eq (by
      rw [slot_nat (by omega) ho, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
  rw [e]
  exact read_word m (by omega) (by omega) k hk

theorem frame_read (m : MachineState) {j off : Nat} (hj : j < 824) (ho : off < 64)
    (al : off % 8 = 0) (k : Nat) (hk : k < 2) {x : Nat} (h : x = 0x92000 + 64 * j + off + 4 * k) :
    TopBatch.read m x = half m (frameAt j off) k := by
  rw [h]; exact read_frame m hj ho al k hk

/-! ### Data and output -/

variable {m : MachineState} {P r : Nat} {es le re : List Ent} {lr lx ly : Nat → Ent → Nat × Nat}
  {c cx cy : Nat} {Lu Ru O : List Nat}

theorem kid_row (hP2 : P < 412) {j : Nat} (hj : j = 2 * P ∨ j = 2 * P + 1)
    (k : Kid m j le lx cx Lu) (i : Nat) (hi : i < Lu.length) :
    TopBatch.read m (outAt j + 4 * i) = ptrP j Lu[i] ∧ Lu[i] < le.length ∧
      ptrP j Lu[i] % 4 = 0 ∧ ptrP j Lu[i] + 32 ≤ (lists j).toNat + 64 * HT3.Frames.capacity j ∧
      (lists j).toNat + 64 * HT3.Frames.capacity j ≤ 2^24 := by
  have r := out_get _ _ i k.list (by simpa using hi)
  simp only [List.getElem_map] at r
  have lt := k.idx _ (List.getElem_mem hi)
  have bd := k.node.bound
  have cp := k.cap
  have A1 := (out_facts j (by omega)).1
  have W := wideL j (by omega)
  exact ⟨r, lt, by unfold ptrP; omega, by unfold ptrP; omega, W⟩

theorem data_of (hP : 2 ≤ P) (hP2 : P < 412) (hr : r ≤ 2 * HT3.Frames.capacity P)
    (node : Node m P es lr c) (top : Head m P r)
    (kl : Kid m (2 * P) le lx cx Lu) (kr : Kid m (2 * P + 1) re ly cy Ru) :
    TopBatch.Next.Data (gP P r Lu.length Ru.length hP hP2 hr kl.size kr.size) m := by
  have P8 : P < 824 := by omega
  have row (i : Nat) (hi : i < Lu.length) := kid_row hP2 (Or.inl rfl) kl i hi
  have col (i : Nat) (hi : i < Ru.length) := kid_row hP2 (Or.inr rfl) kr i hi
  have spanOf (x : Nat) (h4 : x % 4 = 0) (h32 : x + 32 ≤ 2^24) :
      TopCombine.span (TopBatch.w x) 32 := by
    rw [TopCombine.span, TopBatch.small (by omega), show MEMORY_BYTES = 16777216 from rfl]
    exact ⟨h4, by omega⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show TopBatch.read m (0x92000 + 64 * P) = _
    rw [frame_read m P8 (show 0 < 64 by decide) rfl 0 (by decide) (by omega)]
    exact node.start
  · exact top.comp
  · exact top.out
  · exact top.stop
  · show TopBatch.read m (0x92000 + 128 * P + 112) = _
    rw [frame_read m (j := 2 * P + 1) (by omega) (show 48 < 64 by decide) rfl 0 (by decide)
      (by omega)]
    exact kr.out
  · show TopBatch.read m (0x92000 + 128 * P + 116) = outAt (2 * P + 1) + 4 * Ru.length
    rw [frame_read m (j := 2 * P + 1) (by omega) (show 48 < 64 by decide) rfl 1 (by decide)
      (by omega)]
    exact kr.used
  · intro i hi
    obtain ⟨e, -, h4, h32, hb⟩ := row i hi
    show TopCombine.span (TopBatch.w (TopBatch.read m (outAt (2 * P) + 4 * i))) 32
    rw [e]; exact spanOf _ h4 (by omega)
  · intro i hi
    obtain ⟨e, -, h4, h32, hb⟩ := col i hi
    show TopCombine.span (TopBatch.w (TopBatch.read m (outAt (2 * P + 1) + 4 * i))) 32
    rw [e]; exact spanOf _ h4 (by omega)

theorem entries_of (hP2 : P < 412) {g : TopBatch.Next.Layout} (ga : g.a = (lists P).toNat)
    (gd : g.d = outAt P) (node : Node m P es lr c) (hc : c ≤ 2 * HT3.Frames.capacity P) :
    ∀ (O : List Nat) (p : Nat), TopBatch.Output m p (O.map (ptrP P)) → (∀ k ∈ O, k < es.length) →
      TopBatch.Next.Entries g m p (itemsOf m P O)
  | [], _, _, _ => trivial
  | k :: O, p, h, idx => by
    obtain ⟨-, -, L3, -⟩ := lay_facts hP2
    have := (out_facts P (by omega)).2.2.2.1
    have bd := node.bound
    have lk := idx k (by simp)
    have A1 := (out_facts P (by omega)).1
    refine ⟨h.1, by rw [ga]; unfold ptrP; omega, ⟨by unfold ptrP; omega, by unfold ptrP; omega⟩,
      by rw [gd]; unfold ptrP; omega, rfl, ?_⟩
    exact entries_of hP2 ga gd node hc O (p + 4) h.2 (fun k' hk => idx k' (by simp [hk]))

theorem survivors_of (hP2 : P < 412) (node : Node m P es lr c)
    (hc : c ≤ 2 * HT3.Frames.capacity P) :
    ∀ O : List Nat, (∀ k ∈ O, k < es.length) →
      TopBatch.survivors (itemsOf m P O) = (loneB es O).map (ptrP P)
  | [], _ => rfl
  | k :: O, idx => by
    obtain ⟨-, -, L3, -⟩ := lay_facts hP2
    have := (out_facts P (by omega)).2.2.2.1
    have A1 := (out_facts P (by omega)).1
    have bd := node.bound
    have lk := idx k (by simp)
    have ih := survivors_of hP2 node hc O (fun k' hk => idx k' (by simp [hk]))
    have fl := read_slot node k lk (by omega) A1
    have li := lone_iff es k lk
    simp only [itemsOf, List.map_cons, TopBatch.survivors] at ih ⊢
    rw [show ptrP P k + 28 = (lists P).toNat + 32 * k + 28 from rfl, fl, ih]
    unfold loneB
    rw [List.filter_cons]
    by_cases h0 : flag (es.map Ent.v) es[k].v = 0
    · rw [if_pos h0, if_pos (li.1 h0)]; rfl
    · rw [if_neg h0, if_neg (fun h => h0 (li.2 h))]

/-! ### The two tests -/

theorem label_word {j : Nat} (hj : j < 824) (k : Kid m j le lx cx Lu) (i : Nat)
    (hi : i < Lu.length) {q : Reg} (hq : m.getReg q = TopBatch.w (outAt j + 4 * i)) :
    TopCombine.label m q = TopBatch.w (half m (slotAt j Lu[i] + 24) 0) := by
  have r := out_get _ _ i k.list (by simpa using hi)
  simp only [List.getElem_map] at r
  have lt := k.idx _ (List.getElem_mem hi)
  have bd := k.node.bound
  have cp := k.cap
  have A1 := (out_facts j hj).1
  have W := wideL j hj
  rw [TopCombine.label, TopBatch.Next.pointed m q _ hq, r,
    show TopBatch.w (ptrP j Lu[i]) + 24 = TopBatch.w (ptrP j Lu[i] + 24) from bv_ofNat_add _ _,
    TopBatch.word_read,
    show ptrP j Lu[i] + 24 = (lists j).toNat + 32 * Lu[i] + 24 + 4 * 0 by unfold ptrP; omega,
    read_rec m (by omega) A1 (by decide) rfl 0 (by decide)]
  rfl

theorem label_iff (hP : 2 ≤ P) (hP2 : P < 412) (kl : Kid m (2 * P) le lx cx Lu)
    (kr : Kid m (2 * P + 1) re ly cy Ru) (i j : Nat) (hi : i < Lu.length) (hj : j < Ru.length)
    (h29 : m.getReg .x29 = TopBatch.w (outAt (2 * P) + 4 * i))
    (h31 : m.getReg .x31 = TopBatch.w (outAt (2 * P + 1) + 4 * j)) :
    TopCombine.label m .x29 = TopCombine.label m .x31 ↔
      agree P (atE le Lu[i]) (atE re Ru[j]) = true := by
  have li := kl.idx _ (List.getElem_mem hi)
  have rj := kr.idx _ (List.getElem_mem hj)
  have e1 : (2 * P) / 2 = P := by omega
  have e2 : (2 * P + 1) / 2 = P := by omega
  have a1 := (kl.node.slots _ li).label
  have a2 := (kr.node.slots _ rj).label
  rw [e1] at a1
  rw [e2] at a2
  rw [label_word (by omega) kl i hi h29, label_word (by omega) kr j hj h31, agree, atE, atE,
    List.getD_eq_getElem _ _ li, List.getD_eq_getElem _ _ rj, beq_iff_eq]
  constructor
  · intro h
    have := ofNat_half_inj h
    rw [a1, a2] at this
    exact this
  · intro h
    rw [a1, a2, h]

theorem agrees_iff (hP2 : P < 412) (node : Node m P es (joinLR P) c)
    (hc : c ≤ 2 * HT3.Frames.capacity P) (small : SmallLR es) {k : Nat} (hk : k < es.length)
    {x y : Nat} (hx : x < 2^32) (hy : y < 2^32) (h8 : m.getReg .x8 = TopBatch.w (lists P).toNat)
    (h17 : m.getReg .x17 = TopBatch.w (ptrP (2 * P) x))
    (h18 : m.getReg .x18 = TopBatch.w (ptrP (2 * P + 1) y)) :
    TopCombine.agrees m (TopCombine.slot m k) ↔ (es[k].li == x && es[k].ri == y) = true := by
  have bd := node.bound
  have A1 := (out_facts P (by omega)).1
  have W := wideL P (by omega)
  have WL := wideL (2 * P) (by omega)
  have WR := wideL (2 * P + 1) (by omega)
  obtain ⟨sl, sr⟩ := small _ (List.getElem_mem hk)
  have sk := node.slots k hk
  have slotE : TopCombine.slot m k = TopBatch.w ((lists P).toNat + 32 * k) := by
    rw [TopCombine.slot, h8]; exact bv_ofNat_add _ _
  have rd (off : Nat) (ho : off < 32) (ho8 : off % 8 = 0) (t : Nat) (ht : t < 2) :
      TopCombine.read m (TopCombine.slot m k + BitVec.ofNat 64 (off + 4 * t)) =
        TopBatch.w (half m (slotAt P k + BitVec.ofNat 64 off) t) := by
    rw [slotE, bv_ofNat_add, TopBatch.word_read, ← Nat.add_assoc,
      read_rec m (by omega) A1 ho ho8 t ht]
  have lw : TopCombine.read m (TopCombine.slot m k + 16) =
      TopBatch.w ((lists (2 * P)).toNat + 32 * es[k].li) := by
    have := rd 16 (by decide) rfl 0 (by decide)
    rw [show (16 : Nat) + 4 * 0 = 16 from rfl] at this
    rw [show TopCombine.slot m k + 16 = TopCombine.slot m k + BitVec.ofNat 64 16 from rfl, this]
    congr 1
    rw [show slotAt P k + BitVec.ofNat 64 16 = slotAt P k + 16 from rfl, sk.left, joinLR, slotAt,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have rw' : TopCombine.read m (TopCombine.slot m k + 20) =
      TopBatch.w ((lists (2 * P + 1)).toNat + 32 * es[k].ri) := by
    have := rd 16 (by decide) rfl 1 (by decide)
    rw [show (16 : Nat) + 4 * 1 = 20 from rfl] at this
    rw [show TopCombine.slot m k + 20 = TopCombine.slot m k + BitVec.ofNat 64 20 from rfl, this]
    congr 1
    rw [show slotAt P k + BitVec.ofNat 64 16 = slotAt P k + 16 from rfl, sk.right, joinLR]
    show (slotAt (2 * P + 1) es[k].ri).toNat = _
    rw [slotAt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have inj (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
      TopBatch.w a = TopBatch.w b ↔ a = b := by
    constructor
    · intro h
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
        at this
    · intro h; rw [h]
  rw [TopCombine.agrees, lw, rw', h17, h18, ptrP, ptrP, inj _ _ (by omega) (by omega),
    inj _ _ (by omega) (by omega), Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  omega

#print axioms data_of
#print axioms entries_of
#print axioms survivors_of
#print axioms label_iff
#print axioms agrees_iff

end Alias29.U2752.Top.Mem
