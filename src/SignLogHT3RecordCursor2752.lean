import SignLogHT3RecordMove2752

/-! See docs/reduction/SignLogHT3RecordCursor2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk.Bank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3
open TopBatch (read w small read_congr)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1400000

variable {entry s t : MachineState} {j : Nat} {x : Word}

theorem Live.kept (v : Live entry s j) (e : TopSeek.Kept s t) : Live entry t j := by
  have mem (p : Word) : t.getMem p = s.getMem p := congrFun e.mem p
  refine ⟨v.caller.trans (.descend e),(e.regs _ (by decide)).trans v.stack,?_,
    Records.congr e.mem v.links,?_,?_,?_⟩
  · intro i lo hi
    simp only [listStart,listEnd,mem]
    exact v.area i lo hi
  · intro i lo hi
    have a := v.array i lo hi
    simp only [ReadyArray,ArrayIn,InList,listStart,listEnd,mem,read_congr e.mem]
    exact a
  · intro i lo hi
    simp only [listEnd,mem,read_congr e.mem]
    exact v.complete i lo hi
  · intro i lo hi bound
    simp only [Grid,CursorCost.start,read_congr e.mem]
    exact v.grid i lo hi bound

theorem cursor_move (v : Live entry s j) (lo : 2 ≤ j) (hi : j ≤ 4)
    (fr : s.getReg .x4 = frame j) (e : TopSeek.Write s t x) : Move s t j := by
  have addr : (TopSeek.stateAddr s).toNat = atFrame j+24 := by
    rw [atFrame,TopSeek.stateAddr,fr,frame,BitVec.toNat_add,BitVec.toNat_ofNat,
      show (24 : Word).toNat = 24 from rfl,Nat.mod_eq_of_lt (by omega : 0x92000+64*j < 2^64),
      Nat.mod_eq_of_lt (by omega)]
  unfold atFrame at addr
  have same (i : Nat) (b : i < 824) : t.getMem (frame i) = s.getMem (frame i) := by
    apply e.keep
    apply ne_of_apply_ne BitVec.toNat
    rw [frame,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega
  have last : listEnd t j = listEnd s j := by rw [listEnd,listEnd,same j (by omega)]
  refine ⟨⟨?_,?_,last.ge,last.le.trans (v.area _ lo (by omega)).2.2,?_⟩,
    lo,by omega,e.regs _ (by decide),?_,?_,?_⟩
  · intro i _ b; rw [listStart,listStart,same i b]
  · intro i _ b _; rw [listEnd,listEnd,same i b]
  · intro p ge _
    exact e.keep _ (ne_of_apply_ne BitVec.toNat (by omega))
  · intro p hp
    unfold Launch.CallerAddr at hp
    exact e.keep _ (ne_of_apply_ne BitVec.toNat (by omega))
  · intro i a b ne d hd
    have ok : ∀ z ∈ [24,28,44,48,52], z < 64 := by decide
    have := ok d hd
    have away : alignToDword (w (atFrame i+d)) ≠ TopSeek.stateAddr s := by
      apply ne_of_apply_ne BitVec.toNat
      unfold atFrame
      rw [alignToDword_toNat,small (by omega)]
      omega
    rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,e.keep _ away]
  · intro d ge _ lim
    have start : 0xc0000 ≤ upper j := by unfold upper lower; split_ifs <;> omega
    have away : alignToDword (w d) ≠ TopSeek.stateAddr s := by
      apply ne_of_apply_ne BitVec.toNat
      rw [alignToDword_toNat,small (by omega)]
      omega
    rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,e.keep _ away]

theorem Live.written (v : Live entry s j) (lo : 2 ≤ j) (hi : j ≤ 4)
    (fr : s.getReg .x4 = frame j) (e : TopSeek.Write s t x) (grid : Grid t j) :
    Live entry t j := by
  have move := cursor_move v lo hi fr e
  refine move.pending v ?_ grid
  intro p hp side hs
  have last : listEnd t j = listEnd s j := by
    have away : frame j ≠ TopSeek.stateAddr s := by
      rw [TopSeek.stateAddr,fr]
      rcases (show j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl|rfl|rfl <;> decide
    rw [listEnd,listEnd,e.keep _ away]
  unfold InList at hp
  rw [move.start j lo (by omega),last] at hp
  have orig := v.links j lo (by omega) p hp side hs
  obtain ⟨k,pos,room⟩ := hp
  have a := (v.area j lo (by omega)).1
  have b := (limits j).1
  have c : listEnd s j < 2^32 := (extractWord32 _ _).isLt
  have away : p+16 ≠ TopSeek.stateAddr s := by
    apply ne_of_apply_ne BitVec.toNat
    rw [TopSeek.stateAddr,fr,BitVec.toNat_add,show (16 : Word).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by omega)]
    have smallAddr : (frame j + 24).toNat < 0xc0000 := by
      rcases (show j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl|rfl|rfl <;> decide
    omega
  rw [e.keep _ away]
  exact move.toGrowth.extend (by omega) (by omega) _ orig

#print axioms Live.kept
#print axioms Live.written
end Alias29.U2752.SignerLog.HT3Walk.Bank
