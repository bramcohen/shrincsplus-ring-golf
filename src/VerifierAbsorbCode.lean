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

abbrev markRun.res : Result := eval% ((symRun {} markCode 0x1000#64 21).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem markRun : (symRun {} markCode 0x1000#64 21) = some markRun.res := Eq.refl (some markRun.res)
#print axioms markRun
abbrev setupRun.res : Result := eval% ((symRun { noAlias := true } setupCode 0x1000#64 21).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem setupRun : (symRun { noAlias := true } setupCode 0x1000#64 21) = some setupRun.res := Eq.refl (some setupRun.res)
#print axioms setupRun
abbrev saveRun.res : Result := eval% ((symRun {} saveCode 0x1000#64 12).getD ⟨.init, .c 0, .fuel, 0, 0⟩)
theorem saveRun : (symRun {} saveCode 0x1000#64 12) = some saveRun.res := Eq.refl (some saveRun.res)
#print axioms saveRun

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
