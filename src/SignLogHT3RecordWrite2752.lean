import SignLogHT3RecordInsert2752

/-! See docs/reduction/SignLogHT3RecordWrite2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk.Bank
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3
open TopBatch (read w small)
open TopHash (start slot)
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

variable {s t entry : MachineState} {j n m : Nat} {b : Word} {a : BitVec 256}

theorem inserted_move (v : Live entry s j) (lo : 2 ≤ j) (hi : j ≤ 4)
    (fr : s.getReg .x4 = frame j) (h : Matched.Table s n m)
    (room : (slot s).toNat+32 ≤ upper j) (out : Matched.Inserted b s t a n m) :
    Move s t j := by
  have frameEq : (s.getReg .x4).toNat = 0x92000+64*j := by
    rw [fr,frame,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have ft := (out.regs .x4 (by decide)).trans fr
  obtain ⟨first,last⟩ := table_words fr
  obtain ⟨first',last'⟩ := table_words ft
  have startEq : listStart t j = listStart s j := by rw [← first',out.startEq,first]
  have endEq : listEnd t j = listEnd s j + 32 := by rw [← last',out.endEq,last]
  have upperBound : upper j ≤ 0x1ef860 ∧ upper j%8 = 0 := by
    unfold upper lower; split_ifs <;> omega
  have base := (v.area j lo (by omega)).1
  have bottom := (limits j).1
  have same (i : Nat) (a : 2 ≤ i) (b : i < 824) (ne : i ≠ j) :
      t.getMem (frame i) = s.getMem (frame i) := by
    have addr : (frame i).toNat = 0x92000+64*i := by
      rw [frame,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    exact PendingRead.insertion_keeps h out _ (.inr (by omega))
      (ne_of_apply_ne BitVec.toNat (by omega)) (.inl (by omega))
  refine ⟨⟨?_,?_,by omega,by omega,?_⟩,lo,by omega,out.regs _ (by decide),?_,?_,?_⟩
  · intro i a b
    by_cases eq : i = j
    · subst i; exact startEq
    rw [listStart,listStart,same i a b eq]
  · intro i a b ne
    rw [listEnd,listEnd,same i a b ne]
  · intro p ge away
    exact PendingRead.insertion_keeps h out _ (.inr (by omega))
      (ne_of_apply_ne BitVec.toNat (by omega)) (by omega)
  · intro p hp
    unfold Launch.CallerAddr at hp
    exact PendingRead.insertion_keeps h out _ (by omega)
      (ne_of_apply_ne BitVec.toNat (by omega)) (by omega)
  · intro i a b ne d hd
    have ok : ∀ x ∈ [24,28,44,48,52], x < 64 := by decide
    have := ok d hd
    have addr : (alignToDword (w (atFrame i+d))).toNat = atFrame i+d-(atFrame i+d)%8 := by
      rw [alignToDword_toNat,small (by unfold atFrame; omega)]
    unfold atFrame at addr ⊢
    rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,
      PendingRead.insertion_keeps h out (alignToDword (w (0x92000+64*i+d))) (.inr (by omega))
        (ne_of_apply_ne BitVec.toNat (by omega)) (.inl (by omega))]
  · intro d ge al lim
    have addr : (alignToDword (w d)).toNat = d-d%8 := by
      rw [alignToDword_toNat,small (by omega)]
    have range : lower j ≤ upper j := by unfold upper lower; split_ifs <;> omega
    rw [TopBatch.read,TopBatch.read,WordMem.getWord32_eq,WordMem.getWord32_eq,
      PendingRead.insertion_keeps h out (alignToDword (w d)) (.inr (by omega))
        (ne_of_apply_ne BitVec.toNat (by omega)) (.inr (by omega))]

theorem Live.inserted (v : Live entry s j) (lo : 2 ≤ j) (hi : j ≤ 4)
    (fr : s.getReg .x4 = frame j) (h : Matched.Table s n m)
    (room : (slot s).toNat+32 ≤ upper j) (out : Matched.Inserted b s t a n m)
    (pair : Children s j) : Live entry t j := by
  have move := inserted_move v lo hi fr h room out
  apply move.pending v (inserted_links v move fr h out pair)
  have state := out.field h 24 (by decide) (by decide)
  rw [fr] at state
  have eq : read t (atFrame j+24) = read s (atFrame j+24) ∧
      read t (atFrame j+28) = read s (atFrame j+28) := by
    rcases (show j = 2 ∨ j = 3 ∨ j = 4 by omega) with rfl|rfl|rfl <;>
      exact ⟨congrArg (fun x => (extractWord32 x 0).toNat) state,
        congrArg (fun x => (extractWord32 x 1).toNat) state⟩
  unfold Grid
  rw [eq.2,eq.1,move.partner lo hi]
  exact v.grid j lo le_rfl hi

#print axioms inserted_move
#print axioms Live.inserted
end Alias29.U2752.SignerLog.HT3Walk.Bank
