import VerifierLayerCode
import VerifierLayerRows
import IssuedPaths

/-! Form the four-word pair payload, two address words and two
zero words at 4096. Keep the live path pointer separately at 4400. -/
namespace Alias29.U2752.Verifier.LayerDraw
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Wire (mkQuery)
open Alias29.Images.Startup (nodeLo0 nodeLo1)
open Keygen.RootPackets (Pair Nodes)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def tree (s : MachineState) (l : Fin 4) := s.getMem 4320 >>> shift l
def leaf (s : MachineState) (l : Fin 4) := s.getMem (BitVec.ofNat 64 (4328 + 8*l.val))

def packet (l : Fin 4) (tr lf : Word) (p : Pair) : Nat → Word
  | 0 => BitVec.ofNat 64 (4 + l.val*2^8 + lf.toNat*2^12)
  | 1 => tr
  | 2 => nodeLo0 p.1
  | 3 => nodeLo1 p.1
  | 4 => nodeLo0 p.2
  | 5 => nodeLo1 p.2
  | _ => 0

def query (s : MachineState) (l : Fin 4) (p : Pair) :=
  mkQuery 1 le_rfl (packet l (tree s l) (leaf s l) p)

structure Input (s : MachineState) (l : Fin 4) (p : Pair) : Prop where
  nodes : Nodes s p
  data : Rows s
  bound : (leaf s l).toNat < 4096

structure Entry (s : MachineState) (l : Fin 4) (p : Pair) : Prop extends Input s l p where
  pc : s.pc = 8188
  index : s.getReg .x23 = BitVec.ofNat 64 l.val
  ptr : s.getReg .x4 = row l

def call (s : MachineState) := request.res.toState s

variable {s : MachineState} {l : Fin 4} {p : Pair}

theorem setup (pc : s.pc = 8176) (e : Input s 0 p) :
    ∃ t, Steps image s 3 3 t ∧ Entry t 0 p ∧ t.mem = s.mem ∧
      RegsPreserved [.x4,.x23] s t := by
  have step := symRun_sound init (partAt 0 3 (by decide)) s pc trivial
  exact ⟨_,step,⟨⟨⟨e.nodes.lo0,e.nodes.hi0,e.nodes.lo1,e.nodes.hi1⟩,
    fun i j => e.data i j,e.bound⟩,rfl,rfl,rfl⟩,rfl,
    SymState.regsPreserved (st := init.res.st) (by decide) s _⟩

theorem cases4 (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by revert i; decide

private theorem admissible (e : Entry s l p) : request.res.obligs s := by
  simp only [Result.obligs, request.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
    BinOp.eval, e.index, e.ptr]
  rcases cases4 l with rfl|rfl|rfl|rfl <;> decide

theorem Entry.steps (e : Entry s l p) : Steps image s 23 23 (call s) :=
  symRun_sound request (partAt 3 24 (by decide)) s e.pc (admissible e)

theorem Entry.leaf_reg (e : Entry s l p) : (call s).getReg .x26 = LayerDraw.leaf s l := by
  change s.getMem ((s.getReg .x23 <<< (3 : Nat)) + 4328#64) = _
  rw [e.index]
  rcases cases4 l with rfl|rfl|rfl|rfl <;> rfl

theorem Entry.tree_reg (e : Entry s l p) : (call s).getReg .x27 = LayerDraw.tree s l := by
  change s.getMem 4320 >>> ((s.getMem (s.getReg .x4 + 72)).toNat % 64) = _
  rw [e.ptr,(e.data.constants l).2.2.2]
  rcases cases4 l with rfl|rfl|rfl|rfl <;> rfl

theorem outside (s : MachineState) (a : Word)
    (ha : a.toNat < 4096 ∨ 4160 ≤ a.toNat) (ne : a ≠ 4400) :
    (call s).getMem a = s.getMem a := by
  rw [call,Result.toState_getMem]
  apply memEval_frame
  intro kv h eq
  rw [eq] at ha ne
  simp only [request.res,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp only [Addr.eval] at ha ne <;> first | exact absurd ha (by decide) | exact ne rfl

private theorem tag (e : Entry s l p) :
    ((s.getReg .x23 <<< (8 : Nat)) ||| ((call s).getReg .x26 <<< (12 : Nat))) + 4#64 =
    packet l (tree s l) (leaf s l) p 0 := by
  rw [e.index,e.leaf_reg]
  have a : ∀ i : Fin 4, (BitVec.ofNat 64 i.val <<< (8 : Nat)) =
      BitVec.ofNat 64 (i.val * 2^8) := by decide +kernel
  have b := bv_or_shift_eq_add (a := l.val * 2^8) (k := 12) (b := (leaf s l).toNat)
    (by omega) (by decide) (by have := e.bound; omega)
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at b
  rw [a,b,packet,show (4#64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_add]
  congr 1
  omega

theorem Entry.word (e : Entry s l p) (j : Nat) (hj : j < 8) :
    (call s).getMem (4096 + BitVec.ofNat 64 (8*j)) =
      packet l (tree s l) (leaf s l) p j := by
  obtain rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl :
      j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
  · exact tag e
  · exact e.tree_reg
  · exact e.nodes.lo0
  · exact e.nodes.hi0
  · exact e.nodes.lo1
  · exact e.nodes.hi1
  · rfl
  · rfl

theorem Entry.atHash (e : Entry s l p) : Issued.QueryAt image (query s l p) (call s) :=
  ⟨symRun_ecall request (partAt 3 24 (by decide)) s (admissible e) rfl, rfl,
    hashArgumentsValid_of _ 4096 4160 1 rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide),
    hashInput_eq_mkQuery _ 4096 1 le_rfl _ rfl rfl (by decide) (by decide) e.word⟩

end Alias29.U2752.Verifier.LayerDraw
