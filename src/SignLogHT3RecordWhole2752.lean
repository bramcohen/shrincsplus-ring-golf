import SignLogHT3RecordBatch2752
import SignLogHT3RecordWrite2752
import SignLogHT3RecordCursor2752

/-! See docs/reduction/SignLogHT3RecordWhole2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk.Bank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3
open TopBatch (Items read w small survivors)
open TopCombine (loc)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def Whole (s : MachineState) (q : Nat) :=
  ∀ i, q < i → i ≤ 9 → ∃ n, listEnd s i = listStart s i + 32*n

structure Sound (entry s : MachineState) (q : Nat) : Prop extends Live entry s q where
  whole : Whole s q

variable {s t entry : MachineState} {j p m n : Nat} {g : Loop.Layout}
  {im : Image} {b x : Word} {ys : Items} {c : ExecCost} {a : BitVec 256}

theorem Sound.member (v : Sound entry s j) {i : Nat} {u : Word}
    (lo : j < i) (hi : i ≤ 9) (pos : u.toNat = listStart s i + 32*n)
    (lt : u.toNat < read s (atFrame i+44)) : InList s i u := by
  obtain ⟨k,eq⟩ := v.whole i lo hi
  have := v.complete i lo hi
  exact ⟨n,pos,by omega⟩

theorem Sound.later (v : Sound entry s j) (e : Move s t j) : Whole t j := by
  intro i lo hi
  have := e.lo
  rw [e.other _ (by omega) (by omega) (by omega),e.start _ (by omega) (by omega)]
  exact v.whole i lo hi

theorem Sound.kept (v : Sound entry s j) (e : TopSeek.Kept s t) : Sound entry t j := by
  refine ⟨v.toLive.kept e,?_⟩
  have mem (p : Word) : t.getMem p = s.getMem p := congrFun e.mem p
  simp only [Whole,listStart,listEnd,mem]
  exact v.whole

theorem Sound.written (v : Sound entry s j) (lo : 2 ≤ j) (hi : j ≤ 4)
    (fr : s.getReg .x4 = frame j) (e : TopSeek.Write s t x) (grid : Grid t j) :
    Sound entry t j :=
  ⟨v.toLive.written lo hi fr e grid,v.later (cursor_move v.toLive lo hi fr e)⟩

theorem Sound.inserted (v : Sound entry s j) (lo : 2 ≤ j) (hi : j ≤ 4)
    (fr : s.getReg .x4 = frame j) (h : Matched.Table s n m)
    (room : (TopHash.slot s).toNat+32 ≤ upper j) (out : Matched.Inserted b s t a n m)
    (pair : Children s j) : Sound entry t j :=
  ⟨v.toLive.inserted lo hi fr h room out pair,v.later (inserted_move v.toLive lo hi fr h room out)⟩

theorem Sound.batch (v : Sound entry s j) (band : Band j g)
    (code : Matched.Blocks im b) (pc : s.pc = loc b 300)
    (h : Loop.Input g p m s) (a : Loop.Batch im b g p m s t ys c) :
    Sound entry t (j-1) := by
  have e := batch_move band h a
  refine ⟨v.toLive.batch band code pc h a,?_⟩
  intro i lo hi
  by_cases eq : i = j
  · subst i
    refine ⟨g.r+c.blocks,?_⟩
    rw [e.start j e.lo (by omega),start_read _ (by omega : j < 824),
      end_read _ (by omega : j < 824),← band.frame,h.start,a.endEq]
  exact v.later e i (by omega) hi

#print axioms Sound.member
#print axioms Sound.kept
#print axioms Sound.written
#print axioms Sound.inserted
#print axioms Sound.batch
end Alias29.U2752.SignerLog.HT3Walk.Bank
