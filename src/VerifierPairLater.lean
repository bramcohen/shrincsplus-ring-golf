import VerifierPairWriter

/-! After four and six absorbing digits the endpoint bank has grown.
Reload x22 from x24 at the old cursor and append just the new pairs. -/
namespace Alias29.U2752.Verifier.Pairs
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Uniform2752.CountScreen hiding row
open PairWrite
open LayerDraw (part partAt)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

inductive Later where
  | afterFour
  | afterSix

namespace Later

def prev : Later → Fin 9 | afterFour => 0 | afterSix => 4
def dest : Later → Fin 9 | afterFour => 4 | afterSix => 6
def count : Later → Nat | afterFour => 2 | afterSix => 1
def pc : Later → Word | afterFour => 9960 | afterSix => 10396
def stop : Later → Word | afterFour => 10088 | afterSix => 10464
def fee (g : Later) := 2 + 15*g.count

abbrev reloadFour.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x3) (.c 0xfffffffffffffffc#64))
  ⟨⟨{ RegFile.init with r5 := e0, r22 := (.bin .srl (.reg .x24) e0) }, [], []⟩, (.c 0x26f0#64), .fuel, 2, 2⟩
theorem reloadFour : (symRun {} (part 446 2) 9960 2) = some reloadFour.res := by rfl
abbrev reloadSix.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x3) (.c 0xfffffffffffffffe#64))
  ⟨⟨{ RegFile.init with r5 := e0, r22 := (.bin .srl (.reg .x24) e0) }, [], []⟩, (.c 0x28a4#64), .fuel, 2, 2⟩
theorem reloadSix : (symRun {} (part 555 2) 10396 2) = some reloadSix.res := by rfl

theorem code (g : Later) (l : Fin 4) :
    CodeAt image (g.pc + 8) (blocks (oddRow l) (slots l g.prev) g.count) := by
  unfold slots
  rcases shape l with ⟨_,p,odd⟩|⟨_,p,odd⟩ <;> rw [p,odd] <;> cases g
  all_goals first | exact partAt 448 30 (by decide) | exact partAt 557 15 (by decide)

theorem sizes (g : Later) (l : Fin 4) :
    slots l g.prev + g.count = slots l g.dest ∧
    (blocks (oddRow l) (slots l g.prev) g.count).length = 15*g.count ∧
    bump (g.pc + 8) (15*g.count) = g.stop := by
  cases g <;> revert l <;> decide +kernel

variable {u : MachineState} {l : Fin 4} {tree : Nat} {ys : Ends}

theorem reload (g : Later) (start : u.pc = g.pc)
    (limit : u.getReg .x3 = BitVec.ofNat 64 (need l g.dest)) :
    ∃ t, Steps image u 2 2 t ∧ t.pc = g.pc + 8 ∧ RegsPreserved [.x5,.x22] u t ∧
      (∀ p, t.getMem p = u.getMem p) ∧
      (t.getReg .x22).toNat = (t.getReg .x24).toNat / 2^need l g.prev := by
  cases g with
  | afterFour =>
    refine ⟨_,symRun_sound reloadFour (partAt 446 2 (by decide)) u start trivial,rfl,
      SymState.regsPreserved (st := reloadFour.res.st) (by decide) u _,fun _ => rfl,?_⟩
    change (u.getReg .x24 >>> ((u.getReg .x3 + (-4#64)).toNat % 64)).toNat =
      (u.getReg .x24).toNat / 2^need l afterFour.prev
    have shift : ∀ k : Fin 4, (BitVec.ofNat 64 (need k afterFour.dest) + (-4#64)).toNat % 64 =
        need k afterFour.prev := by decide +kernel
    rw [limit,shift,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]
  | afterSix =>
    refine ⟨_,symRun_sound reloadSix (partAt 555 2 (by decide)) u start trivial,rfl,
      SymState.regsPreserved (st := reloadSix.res.st) (by decide) u _,fun _ => rfl,?_⟩
    change (u.getReg .x24 >>> ((u.getReg .x3 + (-2#64)).toNat % 64)).toNat =
      (u.getReg .x24).toNat / 2^need l afterSix.prev
    have shift : ∀ k : Fin 4, (BitVec.ofNat 64 (need k afterSix.dest) + (-2#64)).toNat % 64 =
        need k afterSix.prev := by decide +kernel
    rw [limit,shift,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

/-- The absorbing loop supplies its completed endpoint bank and the
old fixed slots. Only x20 and x21 of the old cursor are needed. -/
theorem run (g : Later) (start : u.pc = g.pc)
    (limit : u.getReg .x3 = BitVec.ofNat 64 (need l g.dest))
    (input : Bank u tree ys (need l g.dest)) (prior : Prefix u tree ys l g.prev)
    (srcPtr : u.getReg .x20 = src (need l g.prev) 0)
    (dstPtr : u.getReg .x21 = dst (slots l g.prev) 0) :
    ∃ z, Steps image u g.fee g.fee z ∧ z.pc = g.stop ∧
      Bank z tree ys (need l g.dest) ∧ Prefix z tree ys l g.dest ∧
      Cursor z (need l g.dest) (slots l g.dest) ∧ RegsPreserved scratch u z ∧
      ∀ w, (∀ p, slots l g.prev ≤ p → p < slots l g.dest →
        ∀ off ∈ PairWrite.fixed, w ≠ dst p off) → z.getMem w = u.getMem w := by
  obtain ⟨t,st,next,regs,mem,mask⟩ := reload g start limit
  have bank : Bank t tree ys (need l g.dest) :=
    ⟨(regs .x14 (by decide)).trans input.treeWord,fun j hj => (mem _).trans (input.lo j hj),
      fun j hj => (mem _).trans (input.mid j hj),
      fun j hj => by rw [regs .x24 (by decide)]; exact input.bit j hj⟩
  have cur : Cursor t (used (oddRow l) (slots l g.prev)) (slots l g.prev) := by
    rw [(active l g.prev).2.2.1]
    exact ⟨(regs .x20 (by decide)).trans srcPtr,(regs .x21 (by decide)).trans dstPtr,mask⟩
  have old : Prefix t tree ys l g.prev := fun j hj d hd => (mem _).trans (prior j hj d hd)
  obtain ⟨eq,len,exit⟩ := sizes g l
  have hc := code g l
  rw [← next] at hc
  obtain ⟨z,steps,endPc,fr,kept,pos,pairs⟩ := complete eq hc bank cur old
  rw [len] at steps
  exact ⟨z,st.trans steps,by rw [endPc,next,len,exit],kept,pairs,pos,
    regs.trans fr.regs (by decide) (by decide),fun w h => (fr.mem w h).trans (mem w)⟩

#print axioms code
#print axioms sizes
#print axioms reload
#print axioms run
end Later
end Alias29.U2752.Verifier.Pairs
