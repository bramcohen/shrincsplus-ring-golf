import SymIrAbbrev2752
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

#print axioms markAt
#print axioms setupAt
#print axioms loopAt
#print axioms saveAt
end Alias29.U2752.Verifier.Absorb
