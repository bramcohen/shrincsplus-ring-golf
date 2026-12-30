import SignLogCapTree2752
import SignLogCapRootIndex2752

/-! See docs/reduction/SignLogCapSearch2752.md, "Induction". The machine
view of the capped search, generic in the layer: the fixed frame fields,
the record counts against each frame's demand counter, the saved cursors,
the record links, the ancestor path of the frame being searched, and the
seek and return states the abstract engine of SignLogCapInduct2752 runs
between. -/
namespace Alias29.U2752.LogCap.View
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Signer.Scan.Attached (Layer)
open LowerFrames (addr count choose w origin level header leaf)
open LogHeap (lists capacity modulus limit output stop)
open TopSeek (word)
open Tree (used demand cursor slot range)
set_option autoImplicit false

variable (l : Layer)

/-- Frames are 1 .. count-1; those below count/2 have children. -/
def Frame (j : Nat) : Prop := 1 ≤ j ∧ j < count l
def Inner (j : Nat) : Prop := 1 ≤ j ∧ j < count l / 2

/-- The frame words the search never writes, as the setup left them. -/
structure Fixed (j : Nat) (s : MachineState) : Prop where
  start : s.getWord32 (addr j + 0) = (lists l j).truncate 32
  limit : s.getWord32 (addr j + 8) = (limit l j (lists l j)).truncate 32
  modulus : s.getWord32 (addr j + 12) = (w (modulus l j)).truncate 32
  left : s.getWord32 (addr j + 16) =
    (if j < count l / 2 then ((w j <<< (7 : Nat)) + 0x92000) else 0).truncate 32
  parent : s.getWord32 (addr j + 20) = (((w j >>> (1 : Nat)) <<< (6 : Nat)) + 0x92000).truncate 32
  header : s.getMem (addr j + 32) = header l j (origin l j) (level l j)
  triple : count l / 2 ≤ j →
    s.getWord32 (addr j + 40) = (72 * leaf l j (origin l j) + 0x80000).truncate 32

/-- Frame j holds `used` records, packed from its list start, within its
capacity. -/
structure Filled (j : Nat) (s : MachineState) : Prop where
  finish : s.getWord32 (addr j + 4) = (lists l j + w (32 * used l s j)).truncate 32
  room : used l s j ≤ capacity l j

/-- The record counts of an inner frame against its demand counter σ.
Demands τ < σ took one record of child τ % 2 each; a saved cursor, or a
pending record (just returned, not yet scanned), adds one on side σ % 2. -/
def Counts (j : Nat) (pending : Bool) (s : MachineState) : Prop :=
  let σ := demand s j
  let extra := pending || cursor s j != 0
  used l s (2*j) = (σ + 1) / 2 + (if extra && σ % 2 == 0 then 1 else 0) ∧
  used l s (2*j+1) = σ / 2 + (if extra && σ % 2 == 1 then 1 else 0)

/-- A saved cursor of a nonroot inner frame is one past a matched partner
among the first `range σ` records of the sibling of the demanded child. -/
def Saved (j : Nat) (s : MachineState) : Prop :=
  cursor s j ≠ 0 → ∃ k, 1 ≤ k ∧ k ≤ range (demand s j) ∧
    cursor s j = slot l (2*j + (1 - demand s j % 2)) k

/-- Record i of frame j: a cell at or above 0xc0000. -/
def Rec (j : Nat) (s : MachineState) (x : Word) : Prop :=
  ∃ i, i < used l s j ∧ x = slot l j i

/-- Every record of a nonroot inner frame links a record of each child. -/
def Links (j : Nat) (s : MachineState) : Prop :=
  ∀ x, Rec l j s x → Rec l (2*j) s (word s x 16) ∧ Rec l (2*j+1) s (word s x 20)

/-- The ancestors of frame q demand the next frame on the path to q and
hold no saved cursor: the search is below them. -/
inductive Path (s : MachineState) : Nat → Prop
  | root : Path s 1
  | down (q : Nat) : 2 ≤ q → cursor s (q/2) = 0 → demand s (q/2) % 2 = q % 2 →
      Path s (q/2) → Path s q

/-- Registers the search keeps throughout. -/
structure Regs (s : MachineState) : Prop where
  ctrl : s.getReg .x3 = 0xb2000
  root : s.getReg .x6 = addr 1
  mode : s.getReg .x7 = 0
  modulus : s.getReg .x27 = 131
  store : s.getReg .x28 = 0xa1fc0
  buffer : s.getReg .x10 = 0x2000
  input : s.getReg .x12 = 0x2040
  length : s.getReg .x11 = 64
  hash : s.getReg .x5 = 0

/-- The frame invariant, with frame `p` possibly holding a pending record. -/
structure Inv (p : Nat) (pending : Bool) (s : MachineState) : Prop where
  regs : Regs s
  fixed : ∀ j, Frame l j → Fixed l j s
  filled : ∀ j, Frame l j → Filled l j s
  counts : ∀ j, Inner l j → Counts l j (pending && j == p) s
  saved : ∀ j, 2 ≤ j → Inner l j → Saved l j s
  links : ∀ j, 2 ≤ j → Inner l j → Links l j s
  root : Root.RootIndex l s

/-- A seek at frame q: pc at the seek code with x4 at frame q, below a
descending path. -/
structure Seek (q : Nat) (s : MachineState) : Prop where
  pc : s.pc = LowerFrames.seekPC l
  frame : s.getReg .x4 = addr q
  inv : Inv l q false s
  path : Path s q
  inside : Frame l q

/-- A return into frame q: x4 at the child c that just appended its record
`used c - 1`, which q's demand asked for. -/
structure Ret (q : Nat) (s : MachineState) : Prop where
  pc : s.pc = LowerFrames.seekPC l + 72
  child : s.getReg .x4 = addr (2*q + demand s q % 2)
  inv : Inv l q true s
  path : Path s q
  inner : Inner l q
  fresh : cursor s q = 0

theorem frame_two : Frame l 2 ∧ Frame l 3 := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩ <;> cases l <;> decide

end Alias29.U2752.LogCap.View
