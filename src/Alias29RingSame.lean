import Alias29RingStale
import Alias29RingInvocation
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

open Digest Loop Retry
noncomputable section

structure Plan.Same (p q : Plan) : Prop where
  hdr : p.hdr = q.hdr
  key : p.key = q.key
  height : p.h = q.h
  table : ∀ j < 46, SameLow (p.tab j) (q.tab j) 56
  last : SameLow p.guard q.guard 56

theorem Plan.Same.stageEq {p q : Plan} (e : Plan.Same p q) (j : Nat) (d : Nat → Node) :
    p.stage j d = q.stage j d := by
  have r := e.table (layer j) (Nat.mod_lt _ (by decide))
  have w : wantW (layer j) (p.tab (layer j)) = wantW (layer j) (q.tab (layer j)) := by
    rw [wantW,wantW,r.half 1 (by decide),r.byte 6 (by decide)]
  have g : Batch.actualGuard (layer j) (p.tab (layer j)) p.guard =
      Batch.actualGuard (layer j) (q.tab (layer j)) q.guard := by
    unfold Batch.actualGuard guardW
    rw [r.half 0 (by decide),e.last.byte 6 (by decide)]
  simp only [stage,Batch.mk.injEq,e.hdr,e.key,e.height,w,g,and_self]

theorem Plan.Same.runEq {p q : Plan} (e : Plan.Same p q) (j : Nat) (d : Nat → Node) :
    p.rounds j d = q.rounds j d := by
  induction j generalizing d with
  | zero => rw [rounds,rounds,e.stageEq]
  | succ j ih => simp only [rounds,e.stageEq,ih]

def clean (x : Accepted) : MachineState :=
  let m := Fields.physical (fun _ => 0) x
  { regs := fun r => if r = .x6 then m 4368#64 else if r = .x7 then m 4360#64 else 0,
    mem := m, pc := 0 }
def cleanItem (x : Accepted) (j : Nat) :=
  packed 0 (own (clean x) (j+1)) (sib (clean x) j) (tailAt (clean x) j &&& 1)
    (BitVec.ofNat 8 (if j < 45 then cap j else 13)) ((clean x).getByte (digitAt j))
def logical (key : BitVec 128) (x : Accepted) : Plan where
  hdr := header (BitVec.ofNat 64 (Pre.position x))
  key := key
  h := height x
  ok := fit x
  tab := cleanItem x
  guard := (clean x).getMem 5160#64
  caps := by
    intro j l
    have a : (BitVec.ofNat 8 (cap j)).zeroExtend 64 = BitVec.ofNat 64 (cap j) := by
      apply BitVec.eq_of_toNat_eq
      have := capBound j
      simp only [BitVec.toNat_setWidth,BitVec.toNat_ofNat];omega
    rw [capW,cleanItem,packed,fifth,if_pos l,a,Tree.shl_ofNat,Nat.mul_comm]
    rfl

theorem itemEq {s : MachineState} {x : Accepted} (h : At s 16775792 ro)
    (a : s.getReg .x6 = (clean x).getReg .x6) (b : s.getReg .x7 = (clean x).getReg .x7)
    (j : Nat) (l : j < 46) (d : s.getByte (digitAt j) = (clean x).getByte (digitAt j)) :
    SameLow (item s j) (cleanItem x j) 56 := by
  have z (i : Nat) : tailAt s i = tailAt (clean x) i := by
    induction i with
    | zero => exact b
    | succ i ih => rw [tailAt,tailAt,ih]
  have u (i : Nat) : own s i = own (clean x) i := by
    induction i with
    | zero => exact a
    | succ i ih => rw [own,own,ih,z]
  have f : s.getByte (capAt j) = BitVec.ofNat 8 (if j < 45 then cap j else 13) := by
    split
    next e => exact readCaps h j e
    next e =>
      have ej : j=45 := by omega
      subst j
      have r := h 757 (by rw [ro,unpack_len];decide)
      exact r.trans (by decide +kernel)
  rw [item,cleanItem,d,f,sib,sib,u,u,z]
  exact packedLow _ _ _ _ _ _ _
#print axioms Plan.Same.runEq
#print axioms itemEq
end
end Alias29.Images.Ring
