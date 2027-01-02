import VerifierAbsorbCode

/-! The control row, decoded suffix and mark words are constant
throughout a tier. x20 and x21 point past the pairs made at its
entry, even as later endpoints accumulate in the bank. -/
namespace Alias29.U2752.Verifier.Absorb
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

end Alias29.U2752.Verifier.Absorb
