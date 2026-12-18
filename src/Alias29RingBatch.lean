import Alias29RingSite
namespace Alias29.Images.Ring
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxHeartbeats 210000
set_option maxRecDepth 4200
open FieldTree ShrincsGolfCandidate.S2795.Wire
open Dp (MemEqOutside)
set_option linter.unusedSimpArgs false
open ShrincsGolfCandidate.S2795.Scheme

structure Batch where
  hdr : Word
  want : Word
  guard : Word
  slot : Nat
  layer : Nat
  cap : Nat
  dst : Nat
  src : Nat
  width : Nat
  data : Nat → Node
  key : BitVec 128
  hl : layer < 46
  hc : cap ≤ 35
  hw : width ≤ 2049
  good : Slot slot
  lo : 65536 ≤ dst
  al : dst%8 = 0
  upper : dst + 32*width ≤ 2^24
  seed : guard ≠ 0#64 → cap = 35

namespace Batch
def base (p : Batch) := 256 + p.layer*2^26
def spec (p : Batch) (i : Nat) : Info :=
  ⟨p.hdr,p.base + (i%2049)*2^14,p.slot,p.want,p.guard,
    by unfold base;have := p.hl;omega, p.good⟩
def input (p : Batch) (i : Nat) :=
  if p.guard = 0#64 then Begin.pair (p.data (2*i%2049)) (p.data ((2*i+1)%2049)) p.cap
  else Begin.seed (seedIn p.key)
theorem degree (p : Batch) (i : Nat) : (p.input i).degree = p.cap := by
  unfold input
  split
  · rfl
  next h => exact (p.seed h).symm
def out (p : Batch) (i : Nat) := p.dst + i*32
theorem valid (p : Batch) {i : Nat} (h : i < p.width) : Valid (p.out i) := by
  have := p.upper
  have := p.al
  unfold Valid out
  omega
def remote (p : Batch) (i : Nat) :=
  65536 ≤ p.src+i*32 ∧ (p.src+i*32+24 ≤ p.dst ∨ p.out p.width ≤ p.src+i*32)

structure Readable (p : Batch) (s : MachineState) : Prop where
  seed : p.guard ≠ 0#64 → SkSeedInMem s p.key
  pairs : p.guard = 0#64 → ∀ i < p.width, ∀ j,
    j = 2*i%2049 ∨ j = (2*i+1)%2049 →
    p.remote j ∧ Here s p.src j (p.data j)

structure LoopAt (p : Batch) (i : Nat) (s : MachineState) : Prop where
  pos : s.pc = if i < p.width then pc 91 else pc 209
  port : Port s p.hdr
  rad : s.getReg .x3 = 131#64
  want : s.getReg .x29 = p.want
  slot : s.getReg .x30 = BitVec.ofNat 64 p.slot
  guard : s.getReg .x31 = p.guard
  index : s.getReg .x22 = BitVec.ofNat 64 i
  lim : s.getReg .x23 = 2049#64
  base : s.getReg .x27 = BitVec.ofNat 64 p.base
  width : s.getReg .x21 = BitVec.ofNat 64 p.width
  dst : s.getReg .x20 = BitVec.ofNat 64 (p.out i)
  src : s.getReg .x19 = BitVec.ofNat 64 p.src
  cap : p.guard = 0#64 → s.getReg .x24 = BitVec.ofNat 64 (256*p.cap)
  read : Readable p s

variable {p : Batch} {i : Nat} {s t : MachineState}
theorem inputs (h : LoopAt p i s) (l : i < p.width) :
    Prime (p.spec i) s i ∧ Supply (p.spec i) s i (p.input i) ∧ WriteTo s (p.out i) i p.width := by
  have lt := l.trans_le p.hw
  refine ⟨⟨h.pos.trans (if_pos l),h.port,h.rad,h.want,h.slot,h.guard,h.index,h.lim,?_,lt⟩,
    ?_,⟨p.valid l,p.hw,l,h.dst,h.width,h.index⟩⟩
  · change _ = BitVec.ofNat 64 (p.base + (i%2049)*2^14)
    rw [h.base,h.index,Nat.mod_eq_of_lt lt,Tree.shl_ofNat,BitVec.add_comm,BitVec.ofNat_add (x:=p.base)]
  · unfold input
    split
    next eq => exact ⟨eq,p.hc,h.cap eq,p.src,h.src,
      (h.read.pairs eq i l _ (.inl rfl)).2,(h.read.pairs eq i l _ (.inr rfl)).2⟩
    next eq => exact ⟨eq,p.key,h.read.seed eq,rfl⟩
#print axioms inputs
end Batch
end Alias29.Images.Ring
