import SymIrAbbrev2752
import VerifierAbsorbMemory
namespace Alias29.U2752.Verifier.Absorb
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Uniform2753.CountScreen (Row)
open PairWrite (Ends Bank Prefix src dst)
open FoldRound (Node Address)
open PairSelector hiding row
open Pairs (selectorBase Selectors)
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 950000

open LayerDraw (part partAt)

inductive Tier where
  | first
  | middle
  | last

namespace Tier

def pc : Tier → Word | first => 9656 | middle => 10092 | last => 10468
def head : Tier → Fin 9 | first => 0 | middle => 4 | last => 6
def stop : Tier → Nat | first => 4 | middle => 6 | last => 9

theorem bounds (g : Tier) : g.head.val < g.stop ∧ g.stop ≤ 9 := by cases g <;> decide

theorem slots (g : Tier) (l : Fin 4) (i : Fin 9) (lo : g.head.val ≤ i.val) (hi : i.val < g.stop) :
    PairWrite.slots l g.head = PairWrite.slots l i := by
  unfold PairWrite.slots
  congr 1
  cases g <;> simp [head,stop,Row.delay] at lo hi ⊢ <;> split_ifs <;> omega

end Tier

def markCode := [mv 30 0] ++ Verifier.mark
def setupCode := ChainDigit.setup ++ [ld 8 9 0,addi 9 9 8] ++ FoldRound.Cursor.init
def saveCode := ChainDigit.finish ++ Verifier.save ++ [Verifier.branch 6 25 3 (-75)]

abbrev markRun.res : Result :=
  let e0 := (bA (eR .x4) (eC 80))
  let e1 := (.ld e0)
  let e2 := (bL (eR .x25) (eC 5))
  let e3 := (bA e1 e2)
  let e4 := (bL (eR .x25) (eC 3))
  let e5 := (bA e4 (eC 0x4000))
  let e6 := (.ld e5)
  ⟨⟨{ RegFile.init with r10 := (.ld e3), r11 := (.ld (bA e3 (eC 8))), r12 := (.ld (bA e3 (eC 16))), r13 := (bO (bO (bL (eR .x1) (eC 12)) (bL (eR .x26) (eC 16))) (bL (eR .x25) (eC 28))), r14 := (eR .x27), r15 := (bS (bS (.ld (bA (eR .x4) (eC 48))) (.bin .sltu (eR .x25) (eC 0))) e6), r16 := e6, r17 := e4, r18 := e5, r30 := (eC 0) }, [], [.valid ⟨(some e4), 0x4000#64⟩ 8, .valid (mA .x4 48) 8, .valid ⟨(some e3), 16#64⟩ 8, .valid ⟨(some e3), 8#64⟩ 8, .valid ⟨(some e3), 0#64⟩ 8, .valid (mA .x4 80) 8]⟩, (eC 0x1054), .fuel, 21, 21⟩
theorem markRun : (symRun {} markCode 0x1000#64 21) = some markRun.res := by rfl
abbrev setupRun.res : Result :=
  let e0 := (.ld (eR .x9))
  let e1 := (bL (eR .x15) (eC 33))
  ⟨⟨{ RegFile.init with r5 := (eC 0), r6 := (eR .x10), r7 := (eR .x11), r8 := e0, r9 := (bA (eR .x9) (eC 8)), r10 := (eC 0x1000), r11 := (eC 64), r12 := (eC 0x1040), r13 := (bA (eR .x13) e1), r16 := (bA e0 (bL (eR .x16) (eC 1))), r17 := e1, r29 := (eC 131), r30 := (eC 0x200000000), r31 := (eR .x12) }, [(⟨none, 0x1038#64⟩, (eC 0)), (⟨none, 0x1030#64⟩, (eC 0)), (⟨none, 0x1028#64⟩, (eC 0)), (⟨none, 0x1020#64⟩, (eC 0)), (⟨none, 0x1008#64⟩, (eR .x14))], [.ne (mA .x9 0) ⟨none, 0x1008#64⟩, .ne (mA .x9 0) ⟨none, 0x1020#64⟩, .ne (mA .x9 0) ⟨none, 0x1028#64⟩, .ne (mA .x9 0) ⟨none, 0x1030#64⟩, .ne (mA .x9 0) ⟨none, 0x1038#64⟩, .valid (mA .x9 0) 8]⟩, (eC 0x1054), .fuel, 21, 21⟩
theorem setupRun : (symRun { noAlias := true } setupCode 0x1000#64 21) = some setupRun.res := by rfl
abbrev saveRun.res : Result :=
  let e0 := (bL (eR .x25) (eC 4))
  let e1 := (bL (eR .x31) (eR .x25))
  let e2 := (bA (eR .x25) (eC 1))
  ⟨⟨{ RegFile.init with r5 := (bA e0 (eC 0x1000)), r6 := e1, r10 := (eR .x6), r11 := (eR .x7), r12 := (eR .x31), r24 := (bO (eR .x24) e1), r25 := e2 }, [(⟨(some e0), 0x1618#64⟩, (eR .x7)), (⟨(some e0), 0x1610#64⟩, (eR .x6))], [.valid ⟨(some e0), 0x1618#64⟩ 8, .valid ⟨(some e0), 0x1610#64⟩ 8]⟩, (.ite .ltu e2 (eR .x3) (eC 0xf00) (eC 0x1030)), .branch, 12, 12⟩
theorem saveRun : (symRun {} saveCode 0x1000#64 12) = some saveRun.res := by rfl

theorem markAt (g : Tier) : CodeAt image g.pc markCode := by
  cases g
  · exact partAt 370 21 (by decide)
  · exact partAt 479 21 (by decide)
  · exact partAt 573 21 (by decide)

theorem setupAt (g : Tier) : CodeAt image (g.pc + 84) setupCode := by
  cases g
  · exact partAt 391 21 (by decide)
  · exact partAt 500 21 (by decide)
  · exact partAt 594 21 (by decide)

theorem loopAt (g : Tier) :
    Half.Layout image (g.pc + 172) (FoldRound.body (some 0)) := by
  have code : CodeAt image (g.pc + 168) (Half.code (FoldRound.body (some 0))) := by
    cases g
    · exact partAt 412 22 (by decide)
    · exact partAt 521 22 (by decide)
    · exact partAt 615 22 (by decide)
  have hc := Half.layoutAt code rfl
  rw [BitVec.add_assoc] at hc
  exact hc

theorem saveAt (g : Tier) : CodeAt image (g.pc + 256) saveCode := by
  cases g
  · exact partAt 434 12 (by decide)
  · exact partAt 543 12 (by decide)
  · exact partAt 637 12 (by decide)
end
section
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open Uniform2753.CountScreen (Row)
open PairWrite (Ends Bank Prefix src dst)
open FoldRound (Node Address)
open PairSelector hiding row
open Pairs (selectorBase Selectors)
set_option autoImplicit false
set_option maxRecDepth 9500
set_option maxHeartbeats 950000

open LayerDraw (row)

def index (l : Fin 4) (k : Nat) := (layer l.val).plain + k
def sel (l : Fin 4) (k : Nat) := row l + 192 + BitVec.ofNat 64 (8*k)
def markPtr (l : Fin 4) (i : Fin 9) := Plain.record l (index l i.val)
def markNode (s : MachineState) (l : Fin 4) (i : Fin 9) := Plain.marks s l (index l i.val)
def offset (l : Fin 4) (i : Fin 9) := BitVec.ofNat 64 (RankFront.output + 8*index l i.val)
def digit (l : Fin 4) (v : Draw.Entry l.val) (i : Fin 9) :=
  v.word (Fin.natAdd (layer l.val).plain i)
def start (l : Fin 4) (v : Draw.Entry l.val) (i : Fin 9) :=
  (layer l.val).start v.word (Fin.natAdd (layer l.val).plain i)
def address (s : MachineState) (l : Fin 4) (i : Fin 9) : Address :=
  ⟨l.val,(LayerDraw.tree s l).toNat,(LayerDraw.leaf s l).toNat,index l i.val⟩

def Marks (s u : MachineState) (l : Fin 4) := ∀ i : Fin 9,
  let a := markPtr l i
  FoldRound.Represents (u.getMem a) (u.getMem (a+8)) (u.getMem (a+16)) (markNode s l i)

structure Control (s u : MachineState) (l : Fin 4) (v : Draw.Entry l.val) : Prop where
  layerWord : u.getReg .x1 = BitVec.ofNat 64 l.val
  ptr : u.getReg .x4 = row l
  leaf : u.getReg .x26 = LayerDraw.leaf s l
  tree : u.getReg .x27 = LayerDraw.tree s l
  bound : (LayerDraw.leaf s l).toNat < 4096
  data : LayerDraw.Rows u
  selectors : Selectors u
  valid : (layer l.val).Valid v.word
  marks : Marks s u l
  word : ∀ i : Fin 9, u.getMem (offset l i) = BitVec.ofNat 64 (digit l v i)

structure Live (s u : MachineState) (l : Fin 4) (v : Draw.Entry l.val)
    (g : Tier) (k : Nat) (ys : Ends) : Prop extends Control s u l v where
  pc : u.pc = if k < g.stop then g.pc else g.pc + 304
  pos : u.getReg .x25 = BitVec.ofNat 64 (index l k)
  limit : u.getReg .x3 = BitVec.ofNat 64 (index l g.stop)
  slotPtr : u.getReg .x21 = dst (PairWrite.slots l g.head) 0
  endpointPtr : u.getReg .x20 = src (PairWrite.need l g.head) 0
  selector : u.getReg .x9 = sel l k
  bank : Bank u (LayerDraw.tree s l).toNat ys (index l k)
  mask : (u.getReg .x24).toNat < 2^index l k
  pairs : Prefix u (LayerDraw.tree s l).toNat ys l g.head

def scratch := [.x8,.x9,.x28] ++ Plain.scratch
def clobber := [.x24,.x25] ++ scratch

structure Frame (u z : MachineState) (l : Fin 4) (a b : Nat) : Prop where
  regs : RegsPreserved clobber u z
  mem : ∀ p, Safe p → p.toNat < 5648+16*index l a ∨ 5648+16*index l b ≤ p.toNat →
    z.getMem p = u.getMem p

variable {s u z : MachineState} {l : Fin 4} {v : Draw.Entry l.val} {g : Tier}
  {i : Fin 9} {ys : Ends} {k : Nat}

theorem index_le (l : Fin 4) (h : k ≤ 9) : index l k ≤ 22 := by
  have := (Plain.size l).2
  unfold index
  omega

theorem endpoint (a : Control s u l v) (i : Fin 9) :
    let n := digit l v i
    let st := start l v i
    BitVec.ofNat 64 ((layer l.val).width-1) - BitVec.ofNat 64 n = BitVec.ofNat 64 st ∧
    n ≤ (layer l.val).width-1 ∧ st+n = (layer l.val).width-1 ∧ st+n < 128 := by
  have same : ∀ (j : Fin 4) (d : Fin 9),
      (layer j.val).widths (Fin.natAdd (layer j.val).plain d) = (layer j.val).width ∧
      (layer j.val).width ≤ 54 := by decide +kernel
  have ok := a.valid.1 (Fin.natAdd (layer l.val).plain i)
  obtain ⟨eq,cap⟩ := same l i
  rw [eq] at ok
  simp only [digit,start,Row.start,eq]
  exact ⟨BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega),by omega,by omega,by omega⟩

theorem locations : ∀ l : Fin 4, ∀ i : Fin 9,
    let j := BitVec.ofNat 64 (index l i.val)
    Plain.record l 0 + (j <<< (5 : Nat)) = markPtr l i ∧
    (j <<< (3 : Nat)) + 16384#64 = offset l i ∧
    8192 ≤ (markPtr l i).toNat ∧ (markPtr l i).toNat < 12500 ∧
    16384 ≤ (offset l i).toNat := by decide +kernel
end
end Alias29.U2752.Verifier.Absorb
