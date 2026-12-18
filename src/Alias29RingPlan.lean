import Alias29RingComplete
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

def cap (j : Nat) := if j < 4 then 7 else if j < 8 then 6 else if j < 32 then 8 else
  if j < 44 then 7 else if j = 44 then 11 else 35
theorem capBound (j : Nat) : cap j ≤ 35 := by unfold cap;split_ifs <;> decide

def buffer (j : Nat) := if j%2 = 1 then firstBuf else altBuf
theorem bufferBound (j : Nat) : 65536 ≤ buffer j ∧ buffer j%8=0 ∧ buffer j+2049*32 ≤ 0xc8040 := by
  unfold buffer;split <;> decide
theorem separated (j : Nat) :
    buffer (j+1)+2049*32 ≤ buffer j ∨ buffer j+2049*32 ≤ buffer (j+1) := by
  unfold buffer firstBuf altBuf
  split_ifs <;> omega
theorem bufferStep (j : Nat) : buffer (j+2) = buffer j := by
  rw [buffer,buffer,show (j+2)%2=j%2 by omega]

theorem lastValue (a : BitVec 16) (b : BitVec 8) :
    (a.zeroExtend 64 <<< (14:Nat)) + baseW 45 + ((b.zeroExtend 64 + 13#64) <<< (8:Nat)) ≠ 0#64 := by
  have w : a.zeroExtend 64 = BitVec.ofNat 64 a.toNat := by apply BitVec.eq_of_toNat_eq;simp
  have d : b.zeroExtend 64 = BitVec.ofNat 64 b.toNat := by apply BitVec.eq_of_toNat_eq;simp
  rw [w,d,show baseW 45 = BitVec.ofNat 64 3019899136 from rfl,bv_ofNat_add (a:=b.toNat),
    Tree.shl_ofNat,Tree.shl_ofNat,← BitVec.ofNat_add,← BitVec.ofNat_add]
  exact Pre.ofNat_ne (b:=0) (by omega) (by decide) (by omega)
theorem lastGuard (x q : Word) : guardW 45 x q ≠ 0#64 := lastValue _ _

structure Plan where
  hdr : Word
  key : BitVec 128
  h : Nat
  ok : Height h
  tab : Nat → Word
  guard : Word
  caps : ∀ j, j < 45 → capW (tab j) = BitVec.ofNat 64 (256*cap j)
namespace Plan
def layer (j : Nat) := j%46
def stage (p : Plan) (j : Nat) (d : Nat → Node) : Batch where
  hdr := p.hdr
  want := wantW (layer j) (p.tab (layer j))
  guard := Batch.actualGuard (layer j) (p.tab (layer j)) p.guard
  slot := pos (layer j)
  layer := layer j
  cap := cap (layer j)
  dst := buffer j
  src := buffer (j+1)
  width := width p.h (layer j)
  data := d
  key := p.key
  hl := Nat.mod_lt _ (by decide)
  hc := capBound _
  hw := widthMax _ _
  good := slotOk (Nat.mod_lt _ (by decide))
  lo := (bufferBound j).1
  al := (bufferBound j).2.1
  upper := by have := (bufferBound j).2.2;have := widthMax p.h (layer j);omega
  seed := by
    unfold Batch.actualGuard
    split
    next e => rw [e];exact fun _ => rfl
    next => simp
variable {p : Plan} {j : Nat} {d : Nat → Node}
theorem normLayer (h : j < 46) : layer j = j := Nat.mod_eq_of_lt h
theorem endBound : (p.stage j d).out (p.stage j d).width ≤ 0xc8040 := by
  change buffer j + width p.h (layer j)*32 ≤ _
  have := (bufferBound j).2.2
  have := widthMax p.h (layer j)
  omega
theorem guardEq (h : j < 45) : (p.stage j d).guard = 0#64 := by
  change Batch.actualGuard (layer j) _ _ = _
  rw [Batch.actualGuard,normLayer (by omega),if_neg (by omega)]
theorem guardNe : (p.stage 45 d).guard ≠ 0#64 := lastGuard _ _
def Book (p : Plan) (s : MachineState) :=
  s.getMem 4376#64 = BitVec.ofNat 64 p.h ∧ s.getMem 5160#64 = p.guard ∧
  ∀ j, j < 46 → s.getMem (addr j) = p.tab j
#print axioms lastGuard
end Plan
end Alias29.Images.Ring
