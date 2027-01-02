import VerifierLayerCheckCode
import VerifierLayerCheckWords

/-! Execute the carry extraction and sibling multiply-add. The high
byte test accounts for the two different leaf radices. -/
namespace Alias29.U2752.Verifier.LayerCheck
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Startup (nodeLo0 nodeLo1)
open Uniform2752.CountScreen hiding row
open LayerDraw (Decoded row cases4 partAt)
open Last (wide)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

variable {s t : MachineState} {l : Fin 4} {x : BitVec 144} {v : Draw.Entry l.val}

def clobber : List Reg := [.x3,.x5,.x6,.x7,.x8,.x9,.x10,.x11,.x12,.x13,.x14,.x15]

structure Restored (t u : MachineState) (l : Fin 4) (n : Nat) : Prop where
  pc : u.pc = if n < radix l then 8796 else 8784
  lo : u.getReg .x6 = nodeLo0 (BitVec.ofNat 128 n)
  hi : u.getReg .x7 = nodeLo1 (BitVec.ofNat 128 n)
  regs : RegsPreserved clobber t u
  mem : ∀ q, u.getMem q = t.getMem q

private theorem operands (d : Decoded s t l x v) :
    let a := load.res.toState t
    wide (a.getReg .x7) (a.getReg .x8) * (a.getReg .x9).toNat +
      (a.getReg .x6).toNat = sibling s l v := by
  have addr : ∀ i : Fin 4,
      (BitVec.ofNat 64 i.val <<< (5 : Nat)) + 12640#64 = record i ∧
      (BitVec.ofNat 64 i.val <<< (5 : Nat)) + 12648#64 = record i + 8 := by decide
  change wide (t.getMem ((t.getReg .x23 <<< (5 : Nat)) + 12640#64))
    (t.getMem ((t.getReg .x23 <<< (5 : Nat)) + 12648#64)) *
    (t.getMem (t.getReg .x4 + 32)).toNat +
    (rv64_remu (t.getReg .x29) (t.getMem (t.getReg .x4 + 32))).toNat = _
  obtain ⟨_,_,_,_,_,small,_⟩ := Draw.widths l.val l.isLt
  have ct : newCT l.val < 2^64 := by omega
  rw [d.index, (addr l).1, (addr l).2, d.carry, d.control.1, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ct, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ((Draw.readback l.isLt d.accepted).1.trans ct), sibling, ← stored d]
  rfl

theorem guard (d : Decoded s t l x v) (q : quotient s l < fieldRadix l) :
    ∃ u, Steps image t 18 30 u ∧ Restored t u l (sibling s l v) := by
  let a := load.res.toState t
  let b := restore.res.toState a
  let c := test.res.toState b
  have ready : load.res.obligs t := by
    simp only [Result.obligs,load.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,
      BinOp.eval,d.ptr,d.index]
    rcases cases4 l with rfl|rfl|rfl|rfl <;> decide
  have ta := symRun_sound load (partAt 134 7 (by decide)) t d.pc ready
  have ab := symRun_sound restore (partAt 141 7 (by decide)) a rfl trivial
  have ptr : b.getReg .x4 = row l := d.ptr
  have ok : test.res.obligs b := by
    simp only [Result.obligs,test.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,ptr]
    rcases cases4 l with rfl|rfl|rfl|rfl <;> decide
  have bc := symRun_sound test (partAt 148 4 (by decide)) b rfl ok
  have eq : wide (b.getReg .x6) (b.getReg .x7) = sibling s l v := by
    have h := operands d
    rw [← h]
    exact Last.expand_eq _ _ _ _ (h.trans_lt (fits d q))
  obtain ⟨lo,hi⟩ := Last.limbs _ _ _ eq
  refine ⟨c,(ta.trans ab).trans bc,⟨?_,lo,hi,?_,fun _ => rfl⟩⟩
  · have spec : ∀ i : Fin 4, BitVec.ofNat 64 ((control i ++ [0]).getD 12 0) =
        BitVec.ofNat 64 (shift i) := by decide +kernel
    have sh : b.getMem (row l + 96) = BitVec.ofNat 64 (shift l) :=
      (d.data l 12).trans (spec l)
    change (if (b.getReg .x7 >>> ((b.getMem (b.getReg .x4 + 96)).toNat % 64)).ult 131#64
      then (8796 : Word) else 8784) = _
    rw [ptr,sh,← eq]
    exact if_congr (high _ _ _) rfl rfl
  · have h₁ : RegsPreserved clobber t a :=
      SymState.regsPreserved (st := load.res.st) (by decide) t _
    have h₂ : RegsPreserved clobber a b :=
      SymState.regsPreserved (st := restore.res.st) (by decide) a _
    have h₃ : RegsPreserved clobber b c :=
      SymState.regsPreserved (st := test.res.st) (by decide) b _
    exact fun r hr => (h₃ r hr).trans ((h₂ r hr).trans (h₁ r hr))

end Alias29.U2752.Verifier.LayerCheck
