import SignLogHeapReady2752
import SignLogHeadLayout2752
import SignLogHeadChain2752

/-!
The logical frame heap of one lower tree and what it means for a machine state to realize it
(`docs/reduction/SignLogAtRequestTraversal2752.md`, "Stable heap and execution phases").

The traversal lemmas are stated for one run against a logical heap `H`. A run realizes `H` when
its memory and persistent registers show exactly the data of `H`. Each phase rule proves that a
run realizing `H` reaches a state realizing a successor that is a function of `H` and the hash
alone, and that it emits a call list that is also a function of `H` and the hash. So two runs that
realize the same `H` emit the same calls and realize the same successor. The physical, base and
chosen realizations, and the two owner runs, then need no paired induction.

* `Rec`: the six fields of one 32-byte record. These are the payload limbs at +0 and +8, the two
  child links at +16 and +20, the tag at +24, and at +28 the bucket link (root children) or the
  twin flag (deeper frames).
* `Frame`: the ordered live records of one frame, with its STEP and CUR words.
* `Inputs`: the immutable data the traversal reads. These are the nine words of each tip triple and
  the saved tree word.
* `Heap`: the frames, the active frame and the veto bit.
* `Static l j s`: the descriptor words of frame `j` that the traversal never writes, as installed
  (`LogHeap.Fields` without END, STEP and CUR).
* `Realizes l I H s`: static descriptors, END = START + 32·(record count), STEP, CUR, every live
  record, the room bound, the 128 bucket chains of each root child, the tip triples, the tree word,
  and the persistent registers.
* `AtSeek l I H s`: `Realizes` at the seek of the active frame (pc and x4).

Run-local data stays outside `H`: the saved link at 0xb2000, the count word, caller frames,
chosen marks and exit paths. `Realizes.congr` moves a realization across equal memory and
the kept registers (`Keeps`).

Everything here is a definition or follows from one. There are no hypotheses.
-/

namespace Alias29.U2752.LogHeap.Logical
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Signer.Scan.Attached (Layer)
open LowerFrames (choose w count addr leaf header origin level seekPC)
open LogHeads.Append (Chain)
set_option autoImplicit false

/-- One 32-byte record. -/
structure Rec where
  lo : Word
  hi : Word
  left : BitVec 32
  right : BitVec 32
  tag : BitVec 32
  link : BitVec 32

/-- The dynamic part of one frame. -/
structure Frame where
  recs : List Rec
  step : ℕ
  cur : BitVec 32

/-- The data the traversal reads and never writes. -/
structure Inputs where
  triple : ℕ → ℕ → Word
  tree : Word

/-- The logical heap of one lower tree. -/
structure Heap where
  frame : ℕ → Frame
  active : ℕ
  veto : Bool

/-- The number of tips of a lower tree, and so of source triples. -/
def leaves (l : Layer) : ℕ := choose l 512 992 512

/-- The address of slot `k` of frame `j`. -/
def recAddr (l : Layer) (j k : ℕ) : Word := lists l j + w (32 * k)

/-- The bucket head cell of label `a` at root child `j`. -/
def cell (l : Layer) (j a : ℕ) : Word := heads l j + w (4 * a)

/-- The source word `k` of tip triple `f`. -/
def source (f k : ℕ) : Word := w (0x80000 + 72 * f + 8 * k)

/-- The slots of frame `j` whose tag is `a`, in increasing order, as record addresses. -/
def tagged (l : Layer) (F : Frame) (j a : ℕ) : List Word :=
  ((List.range F.recs.length).filter fun k =>
    (F.recs.getD k ⟨0,0,0,0,0,0⟩).tag = BitVec.ofNat 32 a).map (recAddr l j)

/-- A record at `p`. -/
structure RecAt (s : MachineState) (p : Word) (r : Rec) : Prop where
  lo : s.getMem p = r.lo
  hi : s.getMem (p + 8) = r.hi
  left : s.getWord32 (p + 16) = r.left
  right : s.getWord32 (p + 20) = r.right
  tag : s.getWord32 (p + 24) = r.tag
  link : s.getWord32 (p + 28) = r.link

/-- The descriptor words of frame `j` that the traversal never writes. -/
structure Static (l : Layer) (j : ℕ) (s : MachineState) : Prop where
  start : s.getWord32 (addr j + 0) = (lists l j).truncate 32
  limit : s.getWord32 (addr j + 8) = (LogHeap.limit l j (lists l j)).truncate 32
  modulus : s.getWord32 (addr j + 12) = (w (LogHeap.modulus l j)).truncate 32
  left : s.getWord32 (addr j + 16) =
    (if j < count l / 2 then ((w j <<< (7 : Nat)) + 0x92000) else 0).truncate 32
  parent : s.getWord32 (addr j + 20) = (((w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000).truncate 32
  header : s.getMem (addr j + 32) = header l j (origin l j) (level l j)
  triple : count l / 2 ≤ j →
    s.getWord32 (addr j + 40) = (72 * leaf l j (origin l j) + 0x80000).truncate 32
  out : s.getWord32 (addr j + 48) = (output l j (lists l j)).truncate 32
  used : s.getWord32 (addr j + 52) = (output l j (lists l j)).truncate 32
  stop : s.getWord32 (addr j + 56) = (LogHeap.stop l j (lists l j)).truncate 32

/-- The registers every stable state of the search keeps. -/
structure Regs (H : Heap) (s : MachineState) : Prop where
  state : s.getReg .x2 = 0x18d0
  control : s.getReg .x3 = 0xb2000
  mode : s.getReg .x5 = 0
  root : s.getReg .x6 = 0x92040
  batch : s.getReg .x7 = 0
  packet : s.getReg .x10 = 0x2000
  size : s.getReg .x11 = 64
  output : s.getReg .x12 = 0x2040
  veto : s.getReg .x26 = if H.veto then 1 else 0
  radix : s.getReg .x27 = 131

/-- A machine state shows exactly the logical heap `H` over the inputs `I`. -/
structure Realizes (l : Layer) (I : Inputs) (H : Heap) (s : MachineState) : Prop where
  static : ∀ j, 1 ≤ j → j < count l → Static l j s
  finish : ∀ j, 1 ≤ j → j < count l →
    s.getWord32 (addr j + 4) = (recAddr l j (H.frame j).recs.length).truncate 32
  step : ∀ j, 1 ≤ j → j < count l → s.getWord32 (addr j + 24) = BitVec.ofNat 32 (H.frame j).step
  cur : ∀ j, 1 ≤ j → j < count l → s.getWord32 (addr j + 28) = (H.frame j).cur
  room : ∀ j, 2 ≤ j → j < count l → (H.frame j).recs.length ≤ capacity l j
  root : (H.frame 1).recs = []
  recs : ∀ j, 2 ≤ j → j < count l → ∀ k (hk : k < (H.frame j).recs.length),
    RecAt s (recAddr l j k) ((H.frame j).recs.get ⟨k,hk⟩)
  chains : ∀ j, (j = 2 ∨ j = 3) → ∀ a, a < 128 →
    ∃ d, Chain s (cell l j a) (tagged l (H.frame j) j a) d
  triples : ∀ f, f < leaves l → ∀ k, k < 9 → s.getMem (source f k) = I.triple f k
  tree : s.getMem 0x2008 = I.tree
  regs : Regs H s

/-- A realization at the seek of the active frame. -/
structure AtSeek (l : Layer) (I : Inputs) (H : Heap) (s : MachineState) : Prop where
  real : Realizes l I H s
  pc : s.pc = seekPC l
  active : 1 ≤ H.active ∧ H.active < count l
  frame : s.getReg .x4 = addr H.active

/-- The registers `Regs` reads. -/
def kept : List Reg := [.x2,.x3,.x5,.x6,.x7,.x10,.x11,.x12,.x26,.x27]

/-- `t` agrees with `s` on the kept registers. -/
def Keeps (s t : MachineState) : Prop := ∀ r ∈ kept, t.getReg r = s.getReg r

variable {l : Layer} {I : Inputs} {H : Heap} {s t : MachineState}

/-- A step that clobbers only registers outside `kept` keeps them. -/
theorem keeps_of {L : List Reg} (h : RegsPreserved L s t) (disj : ∀ r ∈ kept, r ∉ L) :
    Keeps s t :=
  fun r hr => h r (disj r hr)

theorem Regs.congr (r : Regs H s) (same : Keeps s t) : Regs H t :=
  ⟨(same _ (by decide)).trans r.state,(same _ (by decide)).trans r.control,
    (same _ (by decide)).trans r.mode,(same _ (by decide)).trans r.root,
    (same _ (by decide)).trans r.batch,(same _ (by decide)).trans r.packet,
    (same _ (by decide)).trans r.size,(same _ (by decide)).trans r.output,
    (same _ (by decide)).trans r.veto,(same _ (by decide)).trans r.radix⟩

private theorem word32_congr (mem : t.mem = s.mem) (a : Word) : t.getWord32 a = s.getWord32 a := by
  simp only [WordMem.getWord32_eq,MachineState.getMem,mem]

private theorem mem_congr (mem : t.mem = s.mem) (a : Word) : t.getMem a = s.getMem a := by
  simp only [MachineState.getMem,mem]

theorem RecAt.congr {p : Word} {r : Rec} (a : RecAt s p r) (mem : t.mem = s.mem) : RecAt t p r :=
  ⟨(mem_congr mem _).trans a.lo,(mem_congr mem _).trans a.hi,
    (word32_congr mem _).trans a.left,(word32_congr mem _).trans a.right,
    (word32_congr mem _).trans a.tag,(word32_congr mem _).trans a.link⟩

theorem Static.congr {j : ℕ} (a : Static l j s) (mem : t.mem = s.mem) : Static l j t :=
  ⟨(word32_congr mem _).trans a.start,(word32_congr mem _).trans a.limit,
    (word32_congr mem _).trans a.modulus,(word32_congr mem _).trans a.left,
    (word32_congr mem _).trans a.parent,(mem_congr mem _).trans a.header,
    fun tip => (word32_congr mem _).trans (a.triple tip),(word32_congr mem _).trans a.out,
    (word32_congr mem _).trans a.used,(word32_congr mem _).trans a.stop⟩

/-- A realization survives any step that leaves memory and the kept registers alone. -/
theorem Realizes.congr (a : Realizes l I H s) (mem : t.mem = s.mem)
    (same : Keeps s t) : Realizes l I H t :=
  ⟨fun j lo hi => (a.static j lo hi).congr mem,
    fun j lo hi => (word32_congr mem _).trans (a.finish j lo hi),
    fun j lo hi => (word32_congr mem _).trans (a.step j lo hi),
    fun j lo hi => (word32_congr mem _).trans (a.cur j lo hi),
    a.room,a.root,
    fun j lo hi k hk => (a.recs j lo hi k hk).congr mem,
    fun j hj b hb => (a.chains j hj b hb).elim fun d c => ⟨d,c.keep mem⟩,
    fun f hf k hk => (mem_congr mem _).trans (a.triples f hf k hk),
    (mem_congr mem _).trans a.tree,
    a.regs.congr same⟩

/-- The installed descriptors give `Static`. -/
theorem Static.of_fields {j : ℕ} (f : Fields l j s) : Static l j s :=
  ⟨f.start,f.limit,f.modulus,f.left,f.parent,f.header,f.triple,f.out,f.used,f.stop⟩

end Alias29.U2752.LogHeap.Logical
