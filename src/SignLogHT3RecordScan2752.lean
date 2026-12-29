import SignLogHT3RecordPick2752

/-! See docs/reduction/SignLogHT3RecordScan2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk.Bank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3
open TopBatch (read w small read_congr)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

variable {s u t entry : MachineState} {j i k : Nat} {b : Word}

def RowExit (entry t : MachineState) (j : Nat) (b : Word) :=
  Sound entry t j ∧ (t.pc = loc b 240 → Children t j)

private theorem stored_cursor {n : Nat}
    (fit : (s.getReg .x16).toNat + 32*n + 32 ≤ 2^24) :
    ((TopSeek.slot s n + 32).truncate 32).toNat = (s.getReg .x16).toNat + 32*n + 32 := by
  have slot : (TopSeek.slot s n).toNat = (s.getReg .x16).toNat + 32*n := by
    rw [TopSeek.slot,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : 32*n<2^64),
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.truncate_eq_setWidth,BitVec.toNat_setWidth,BitVec.toNat_add,slot,
    show (32 : Word).toNat = 32 from rfl,
    Nat.mod_eq_of_lt (by omega : (s.getReg .x16).toNat + 32*n + 32 < 2^64),
    Nat.mod_eq_of_lt (by omega)]

theorem Sound.advance (v : Sound entry u j) (lo : 2 ≤ j) (hi : j ≤ 4)
    (fr : u.getReg .x4 = frame j) (here : t.pc = loc b 141)
    (e : TopSeek.Write u t (TopSeek.incWord u)) : RowExit entry t j b := by
  refine ⟨v.written lo hi fr e ?_,fun pc => ?_⟩
  · have zero := congrArg (fun w => (extractWord32 w 1).toNat) e.stored
    rw [TopSeek.incWord,(WordMem.extractWord32_replaceWord32_same _ _).2,TopSeek.stateAddr,fr] at zero
    left
    rcases (show j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl|rfl|rfl <;> exact zero
  · exact absurd ((BitVec.add_right_inj b).mp (here.symm.trans pc)) (by decide)

theorem Sound.scanned (v : Sound entry s j) (lo : 2 ≤ j) (hi : j ≤ 4)
    (keep : TopSeek.Kept s u) (fr : u.getReg .x4 = frame j)
    (idx : s.getReg .x13 = w i) (lt : i < 2984) (pos : Positioned s j)
    (base : (TopSeek.startAt s .x8).toNat =
      CursorCost.start (atFrame (2*j)) (read s (atFrame j+24)) s)
    (batch : TopSeek.batch s = true) (draw : TopSeek.long s = false)
    (bit : u.getReg .x14 = s.getReg .x14) (ptr : u.getReg .x16 = s.getReg .x16)
    (cur : u.getReg .x20 = TopSeek.current s) (stop : u.getReg .x22 = TopSeek.clipped s)
    (result : CursorCost.Scan b u t k) : RowExit entry t j b := by
  have before := v.kept keep
  cases result with
  | exhausted here e _ => exact before.advance lo hi fr here e
  | @found n here e x y bound fit =>
    have move := cursor_move before.toLive lo hi fr e
    have mark : read t (atFrame j+24) = read u (atFrame j+24) := by
      have m := congrArg (fun w => (extractWord32 w 0).toNat) e.stored
      rw [(WordMem.extractWord32_replaceWord32_other _ _).2,TopSeek.stateAddr,fr] at m
      rcases (show j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl|rfl|rfl <;> exact m
    have next : read t (atFrame j+28) = (u.getReg .x16).toNat + 32*n + 32 := by
      have c := congrArg (fun w => (extractWord32 w 1).toNat) e.stored
      rw [(WordMem.extractWord32_replaceWord32_same _ _).2,stored_cursor fit,TopSeek.stateAddr,fr] at c
      rcases (show j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl|rfl|rfl <;> exact c
    refine ⟨before.written lo hi fr e ?_,fun _ => ?_⟩
    · obtain ⟨r,eq⟩ := pos.2
      right
      refine ⟨r+n+1,?_⟩
      rw [next,mark,move.partner lo hi,CursorCost.moved keep.mem,read_congr keep.mem,ptr,eq,base]
      omega
    · rw [ptr,stop] at bound
      rw [bit,cur,TopSeek.slot,ptr] at x y
      refine v.chosen lo hi idx lt pos batch draw bound ?_ x y
      intro l a d p old
      apply move.toGrowth.extend a d
      have mem (q : Word) : u.getMem q = s.getMem q := congrFun keep.mem q
      simp only [InList,listStart,listEnd,mem]
      exact old

#print axioms Sound.advance
#print axioms Sound.scanned
end Alias29.U2752.SignerLog.HT3Walk.Bank
