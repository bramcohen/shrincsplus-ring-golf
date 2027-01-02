import VerifierAbsorbMemory

/-! The three copies share the 76 instructions from the first
mark instruction through the backward branch. The limit is raised
outside this body. -/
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

abbrev markRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .add (.reg .x4) (.c 80#64))
  let e1 : E := (.ld e0)
  let e2 : E := (.bin .sll (.reg .x25) (.c 5#64))
  let e3 : E := (.bin .add e1 e2)
  let e4 : E := (.bin .sll (.reg .x25) (.c 3#64))
  let e5 : E := (.bin .add e4 (.c 0x4000#64))
  let e6 : E := (.ld e5)
  ⟨⟨{ RegFile.init with r10 := (.ld e3), r11 := (.ld (.bin .add e3 (.c 8#64))), r12 := (.ld (.bin .add e3 (.c 16#64))), r13 := (.bin .or (.bin .or (.bin .sll (.reg .x1) (.c 12#64)) (.bin .sll (.reg .x26) (.c 16#64))) (.bin .sll (.reg .x25) (.c 28#64))), r14 := (.reg .x27), r15 := (.bin .sub (.bin .sub (.ld (.bin .add (.reg .x4) (.c 48#64))) (.bin .sltu (.reg .x25) (.c 0#64))) e6), r16 := e6, r17 := e4, r18 := e5, r30 := (.c 0#64) }, [], [.valid ⟨(some e4), 0x4000#64⟩ 8, .valid ⟨(some (.reg .x4)), 48#64⟩ 8, .valid ⟨(some e3), 16#64⟩ 8, .valid ⟨(some e3), 8#64⟩ 8, .valid ⟨(some e3), 0#64⟩ 8, .valid ⟨(some (.reg .x4)), 80#64⟩ 8]⟩, (.c 0x1054#64), .fuel, 21, 21⟩
theorem markRun : (symRun {} markCode 0x1000#64 21) = some markRun.res := by rfl
abbrev setupRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.ld (.reg .x9))
  let e1 : E := (.bin .sll (.reg .x15) (.c 33#64))
  ⟨⟨{ RegFile.init with r5 := (.c 0#64), r6 := (.reg .x10), r7 := (.reg .x11), r8 := e0, r9 := (.bin .add (.reg .x9) (.c 8#64)), r10 := (.c 0x1000#64), r11 := (.c 64#64), r12 := (.c 0x1040#64), r13 := (.bin .add (.reg .x13) e1), r16 := (.bin .add e0 (.bin .sll (.reg .x16) (.c 1#64))), r17 := e1, r29 := (.c 131#64), r30 := (.c 0x200000000#64), r31 := (.reg .x12) }, [(⟨none, 0x1038#64⟩, (.c 0#64)), (⟨none, 0x1030#64⟩, (.c 0#64)), (⟨none, 0x1028#64⟩, (.c 0#64)), (⟨none, 0x1020#64⟩, (.c 0#64)), (⟨none, 0x1008#64⟩, (.reg .x14))], [.ne ⟨(some (.reg .x9)), 0#64⟩ ⟨none, 0x1008#64⟩, .ne ⟨(some (.reg .x9)), 0#64⟩ ⟨none, 0x1020#64⟩, .ne ⟨(some (.reg .x9)), 0#64⟩ ⟨none, 0x1028#64⟩, .ne ⟨(some (.reg .x9)), 0#64⟩ ⟨none, 0x1030#64⟩, .ne ⟨(some (.reg .x9)), 0#64⟩ ⟨none, 0x1038#64⟩, .valid ⟨(some (.reg .x9)), 0#64⟩ 8]⟩, (.c 0x1054#64), .fuel, 21, 21⟩
theorem setupRun : (symRun { noAlias := true } setupCode 0x1000#64 21) = some setupRun.res := by rfl
abbrev saveRun.res : ShrincsGolfCandidate.M167_2832.Machine.Rv.Result :=
  let e0 : E := (.bin .sll (.reg .x25) (.c 4#64))
  let e1 : E := (.bin .sll (.reg .x31) (.reg .x25))
  let e2 : E := (.bin .add (.reg .x25) (.c 1#64))
  ⟨⟨{ RegFile.init with r5 := (.bin .add e0 (.c 0x1000#64)), r6 := e1, r10 := (.reg .x6), r11 := (.reg .x7), r12 := (.reg .x31), r24 := (.bin .or (.reg .x24) e1), r25 := e2 }, [(⟨(some e0), 0x1618#64⟩, (.reg .x7)), (⟨(some e0), 0x1610#64⟩, (.reg .x6))], [.valid ⟨(some e0), 0x1618#64⟩ 8, .valid ⟨(some e0), 0x1610#64⟩ 8]⟩, (.ite .ltu e2 (.reg .x3) (.c 0xf00#64) (.c 0x1030#64)), .branch, 12, 12⟩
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

#print axioms markAt
#print axioms setupAt
#print axioms loopAt
#print axioms saveAt
end Alias29.U2752.Verifier.Absorb
