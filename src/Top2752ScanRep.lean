import Top2752ScanFlags
import Top2752ScanBlocks
import HT3FrameRead2752

/-!
# The representation of a first-pass state in HT3 memory

Status: defines the relation and proves that it holds after the install and survives any change
outside its footprint; not shown: that any machine step keeps it (later parts).

Definitions. Frame `j` is at `Frames.addr j`; its list starts at `Frames.lists j`, slot `i` at
`slotAt j i = lists j + 32 i`.
* `Slot m p md e l r tw`: the 32 bytes at `p` hold the value of `e` (LO = `nodeLo0`, HI = `nodeLo1`),
  the child fields `l`, `r`, LABEL = `e.v mod 2^120 mod md`, TWIN = `tw`.
* `Node m j es lr c`: START = `lists j`, END = START + 32·|es|, `|es| ≤ c`, every value is below
  `131·2^120`, and slot `i` is `Slot` with modulus `modulus (j/2)` (the parent's), children
  `lr i es[i]` and TWIN = 1 iff the value occurs at least twice in `es`.
  At a tip the children are (`i`, 0): the nonce and zero. At a join they are the slot
  addresses `slotAt (2j) li` and `slotAt (2j+1) ri`.
* `Cursor m j l r s q`: the children have made `(s+1)/2` and `s/2` draws, and STEP, CUR of
  frame `j` encode `(s, q)`: CUR = 0, `q = []` and STEP = `s`; or CUR = START of the partner
  list + 32·`c`, `s` = STEP + 1, `c` is at most the number of partners, and `q` is the queue
  `newP j l.es r.es STEP` with the partners before index `c` removed.
* `Rep m S st`: `Node` at every node of `S`, and `Cursor` at every join. `RepRoot m h` is the
  root's `Half`: `Rep` for both children and `Cursor` at frame 1.
* `Foot S p`: the frame words at offsets 0 and 24 and the slot words below the cap of every
  node of `S`.

Statements.
* `Rep.congr`: memories that agree on `Foot S` give the same `Rep`.
* `Rep.init`: if every frame of `S` has START = END = `lists j` and STEP = CUR = 0, then
  `Rep m S (St.init S)`. `Frames.Fields` (the install's readback) gives those words
  (`fields_words`).
-/

namespace Alias29.U2752.Top.Mem
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.FieldTree
open Alias29.U2752.HT3.Frames (addr lists)
open Alias29.U2752.WordMem
set_option autoImplicit false

/-! ### Words -/

/-- Half `k` of the 64-bit word at `p`, as a number. -/
def half (m : MachineState) (p : Word) (k : Nat) : Nat := (extractWord32 (m.getMem p) k).toNat

def frameAt (j off : Nat) : Word := addr j + BitVec.ofNat 64 off

def startOf (m : MachineState) (j : Nat) := half m (frameAt j 0) 0
def endOf (m : MachineState) (j : Nat) := half m (frameAt j 0) 1
def stepOf (m : MachineState) (j : Nat) := half m (frameAt j 24) 0
def curOf (m : MachineState) (j : Nat) := half m (frameAt j 24) 1

def slotAt (j i : Nat) : Word := BitVec.ofNat 64 ((lists j).toNat + 32 * i)

/-- The TWIN flag of a value in a list. -/
def flag (vs : List Node) (v : Node) : Nat := if 2 ≤ vs.count v then 1 else 0

/-! ### The relation -/

structure Slot (m : MachineState) (p : Word) (md : Nat) (e : Ent) (l r tw : Nat) : Prop where
  lo : m.getMem p = nodeLo0 e.v
  hi : m.getMem (p + 8) = nodeLo1 e.v
  left : half m (p + 16) 0 = l
  right : half m (p + 16) 1 = r
  label : half m (p + 24) 0 = e.v.toNat % 2^120 % md
  twin : half m (p + 24) 1 = tw

structure Node (m : MachineState) (j : Nat) (es : List Ent) (lr : Nat → Ent → Nat × Nat)
    (c : Nat) : Prop where
  start : startOf m j = (lists j).toNat
  finish : endOf m j = (lists j).toNat + 32 * es.length
  bound : es.length ≤ c
  small : ∀ e ∈ es, InMerkle e.v
  slots : ∀ i (h : i < es.length), Slot m (slotAt j i) (modulus (j / 2)) es[i]
    (lr i es[i]).1 (lr i es[i]).2 (flag (es.map Ent.v) es[i].v)

def tipLR (i : Nat) (_ : Ent) : Nat × Nat := (i, 0)

def joinLR (j : Nat) (_ : Nat) (e : Ent) : Nat × Nat :=
  ((slotAt (2 * j) e.li).toNat, (slotAt (2 * j + 1) e.ri).toNat)

/-- The index into the partner list of a queued pair after half-step `t`. -/
def partnerIdx (t : Nat) (p : Nat × Nat) : Nat := if t % 2 = 0 then p.2 else p.1

/-- The number of partners scanned at half-step `t`. -/
def partners (t : Nat) : Nat := t / 2 + t % 2

/-- The partner list's frame at half-step `t`. -/
def partnerFrame (j t : Nat) : Nat := if t % 2 = 0 then 2 * j + 1 else 2 * j

def Cursor (m : MachineState) (j : Nat) (l r : St) (s : Nat) (q : List (Nat × Nat)) : Prop :=
  l.es.length = (s + 1) / 2 ∧ r.es.length = s / 2 ∧
  ((curOf m j = 0 ∧ q = [] ∧ stepOf m j = s) ∨
   (∃ t c, s = t + 1 ∧ stepOf m j = t ∧ c ≤ partners t ∧
      curOf m j = (lists (partnerFrame j t)).toNat + 32 * c ∧
      q = (newP j l.es r.es t).filter fun p => decide (c ≤ partnerIdx t p)))

def Rep (m : MachineState) : Shape → St → Prop
  | .tip j, .tip es => Node m j es tipLR 5
  | .join j tl tr, .join es l r s q =>
    Node m j es (joinLR j) (capAt j) ∧ Rep m tl l ∧ Rep m tr r ∧ Cursor m j l r s q
  | _, _ => False

def RepRoot (m : MachineState) (h : Half) : Prop :=
  Rep m rootShapes.1 h.l ∧ Rep m rootShapes.2 h.r ∧ Cursor m 1 h.l h.r h.s h.q

/-! ### Footprint -/

/-- The words of frame `j` that the first pass changes, and its first `c` slots. -/
def Own (j c : Nat) (p : Word) : Prop :=
  p = frameAt j 0 ∨ p = frameAt j 24 ∨ ∃ i < c, ∃ k < 4, p = slotAt j i + BitVec.ofNat 64 (8 * k)

def Foot : Shape → Word → Prop
  | .tip j, p => Own j 5 p
  | .join j l r, p => Own j (capAt j) p ∨ Foot l p ∨ Foot r p

theorem slot_congr {m m' : MachineState} {p : Word} {md : Nat} {e : Ent} {l r tw : Nat}
    (same : ∀ k < 4, m'.getMem (p + BitVec.ofNat 64 (8 * k)) = m.getMem (p + BitVec.ofNat 64 (8 * k)))
    (h : Slot m p md e l r tw) : Slot m' p md e l r tw := by
  have s0 : m'.getMem p = m.getMem p := by simpa using same 0 (by decide)
  have s1 : m'.getMem (p + 8) = m.getMem (p + 8) := same 1 (by decide)
  have s2 : m'.getMem (p + 16) = m.getMem (p + 16) := same 2 (by decide)
  have s3 : m'.getMem (p + 24) = m.getMem (p + 24) := same 3 (by decide)
  exact ⟨s0.trans h.lo, (s1.trans h.hi), by rw [half, s2]; exact h.left,
    by rw [half, s2]; exact h.right, by rw [half, s3]; exact h.label,
    by rw [half, s3]; exact h.twin⟩

theorem node_congr {m m' : MachineState} {j c : Nat} {es : List Ent} {lr : Nat → Ent → Nat × Nat}
    (same : ∀ p, Own j c p → m'.getMem p = m.getMem p) (h : Node m j es lr c) :
    Node m' j es lr c := by
  have f0 := same _ (Or.inl rfl)
  refine ⟨by rw [startOf, half, f0]; exact h.start, by rw [endOf, half, f0]; exact h.finish,
    h.bound, h.small, fun i hi => slot_congr (fun k hk => same _ ?_) (h.slots i hi)⟩
  exact Or.inr (Or.inr ⟨i, lt_of_lt_of_le hi h.bound, k, hk, rfl⟩)

theorem cursor_congr {m m' : MachineState} {j : Nat} {l r : St} {s : Nat} {q : List (Nat × Nat)}
    (f24 : m'.getMem (frameAt j 24) = m.getMem (frameAt j 24)) (h : Cursor m j l r s q) :
    Cursor m' j l r s q := by
  have st : stepOf m' j = stepOf m j := by rw [stepOf, half, f24]; rfl
  have cu : curOf m' j = curOf m j := by rw [curOf, half, f24]; rfl
  unfold Cursor
  rw [st, cu]
  exact h

theorem Rep.congr {m m' : MachineState} :
    ∀ (S : Shape) (st : St), (∀ p, Foot S p → m'.getMem p = m.getMem p) → Rep m S st →
      Rep m' S st
  | .tip _, .tip _, same, h => node_congr same h
  | .join _ tl tr, .join _ l r _ _, same, ⟨n, hl, hr, c⟩ =>
    ⟨node_congr (fun p hp => same p (Or.inl hp)) n,
      Rep.congr tl l (fun p hp => same p (Or.inr (Or.inl hp))) hl,
      Rep.congr tr r (fun p hp => same p (Or.inr (Or.inr hp))) hr,
      cursor_congr (same _ (Or.inl (Or.inr (Or.inl rfl)))) c⟩
  | .tip _, .join _ _ _ _ _, _, h => h.elim
  | .join _ _ _, .tip _, _, h => h.elim

/-! ### After the install -/

/-- The four changing words of an installed frame. -/
structure Fresh (m : MachineState) (j : Nat) : Prop where
  start : startOf m j = (lists j).toNat
  finish : endOf m j = (lists j).toNat
  step : stepOf m j = 0
  cur : curOf m j = 0

theorem node_init {m : MachineState} {j c : Nat} {lr : Nat → Ent → Nat × Nat} (f : Fresh m j) :
    Node m j [] lr c :=
  ⟨f.start, by rw [f.finish]; rfl, Nat.zero_le _, fun _ h => absurd h (List.not_mem_nil),
    fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem init_es (S : Shape) : (St.init S).es = [] := by
  cases S <;> rfl

theorem Rep.init {m : MachineState} :
    ∀ S : Shape, (∀ j ∈ S.nodes, Fresh m j) → Rep m S (St.init S)
  | .tip j, f => node_init (f j (List.mem_singleton_self j))
  | .join j l r, f => by
    have fj := f j List.mem_cons_self
    refine ⟨node_init fj, Rep.init l fun i hi => f i (List.mem_cons_of_mem _
      (List.mem_append_left _ hi)), Rep.init r fun i hi => f i (List.mem_cons_of_mem _
      (List.mem_append_right _ hi)), ?_⟩
    exact ⟨by rw [init_es]; rfl, by rw [init_es]; rfl, Or.inl ⟨fj.cur, rfl, fj.step⟩⟩

private theorem word_at {t : MachineState} {j : Nat} (hj : j < 824) (k : Nat) (hk : k < 16) :
    t.getWord32 (addr j + BitVec.ofNat 64 (4 * k)) = extractWord32 (t.getMem (frameAt j (k / 2 * 8))) (k % 2) := by
  have loc (n : Nat) (hn : n < 64) : (addr j + BitVec.ofNat 64 n).toNat = 0x92000 + 64 * j + n := by
    rw [BitVec.toNat_add, HT3.Frames.addr_nat (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : n < 2^64)]
    omega
  have half : byteOffset (addr j + BitVec.ofNat 64 (4 * k)) / 4 = k % 2 := by
    rw [byteOffset_eq, loc _ (by omega)]
    omega
  have al : alignToDword (addr j + BitVec.ofNat 64 (4 * k)) = frameAt j (k / 2 * 8) := by
    apply BitVec.eq_of_toNat_eq
    rw [alignToDword_toNat, loc _ (by omega), frameAt, loc _ (by omega)]
    omega
  rw [getWord32_eq, al, half]

theorem lists_lt : ∀ j : Fin 824, (lists j.val).toNat < 2^32 := by
  decide +kernel

theorem fields_words {t : MachineState} {j : Nat} (hj : j < 824)
    (f : HT3.Frames.Fields j t) : Fresh t j := by
  have small := lists_lt ⟨j, hj⟩
  have tr : ((lists j).truncate 32).toNat = (lists j).toNat := by
    rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]; exact Nat.mod_eq_of_lt small
  have s0 := f.start
  have s1 := f.finish
  have s6 := f.step
  have s7 := f.cur
  rw [show (0 : Word) = BitVec.ofNat 64 (4 * 0) from rfl, word_at hj 0 (by decide)] at s0
  rw [show (4 : Word) = BitVec.ofNat 64 (4 * 1) from rfl, word_at hj 1 (by decide)] at s1
  rw [show (24 : Word) = BitVec.ofNat 64 (4 * 6) from rfl, word_at hj 6 (by decide)] at s6
  rw [show (28 : Word) = BitVec.ofNat 64 (4 * 7) from rfl, word_at hj 7 (by decide)] at s7
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [startOf, half, s0, tr]
  · rw [endOf, half, s1, tr]
  · rw [stepOf, half, s6]; rfl
  · rw [curOf, half, s7]; rfl

#print axioms Rep.congr
#print axioms Rep.init
#print axioms fields_words

end Alias29.U2752.Top.Mem
