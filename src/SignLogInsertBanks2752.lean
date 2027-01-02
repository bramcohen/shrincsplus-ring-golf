import SignLogBatchBanks2752

/-! During batch descent, the active row can still receive lazy inserts
before it reaches full. Treat those separately from Loop.Batch. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.SignerLog.Scan.TargetStages.Retry.A5
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open HT3.Launch.Layout (walkCapacity)
open TopBatch (read)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {s t u v : MachineState} {j n : Nat} {b w : Word}

theorem Pool.atOffsets (pool : Pool s)
    (first : ∀ i, 2 ≤ i → i < 824 → listStart t i = listStart s i)
    (same : ∀ i, 2 ≤ i → i < 824 → ∀ d : Nat, d = 48 ∨ d = 56 →
      t.getMem (frame i + BitVec.ofNat 64 d) = s.getMem (frame i + BitVec.ofNat 64 d)) :
    Pool t := by
  intro i lo hi
  obtain ⟨base,out,stop⟩ := pool i lo hi
  refine ⟨(readStart t hi).trans ((first i lo hi).trans ((readStart s hi).symm.trans base)),?_⟩
  have eq (d : Nat) (hd : d = 48 ∨ d = 56)
      (al : alignToDword (BitVec.ofNat 64 d) = BitVec.ofNat 64 d) :
      read t (node i+d) = read s (node i+d) := by
    have e := same i lo hi d hd
    change t.getMem (HT3.Frames.addr i + BitVec.ofNat 64 d) =
      s.getMem (HT3.Frames.addr i + BitVec.ofNat 64 d) at e
    rw [readAt t hi,readAt s hi,TopSeek.word,TopSeek.word,al,e]
  exact ⟨(eq 48 (.inl rfl) rfl).trans out,(eq 56 (.inr rfl) rfl).trans stop⟩

theorem Pool.write (pool : Pool s) (ptr : s.getReg .x4 = frame j) (hi : j < 824)
    (save : TopSeek.Write s t w) : Pool t ∧ BankFrame s t := by
  have eq (i : Nat) (ih : i < 824) (d : Nat) (hd : d = 0 ∨ d = 48 ∨ d = 56) :
      t.getMem (frame i + BitVec.ofNat 64 d) = s.getMem (frame i + BitVec.ofNat 64 d) := by
    apply save.keep
    rw [stateAddr_frame ptr]
    intro bad
    have nat := congrArg BitVec.toNat bad
    rw [frame_add_nat ih d (by omega),frame_add_nat hi 24 (by decide)] at nat
    omega
  refine ⟨pool.atOffsets ?_ (fun i _ ih d hd => eq i ih d (.inr hd)),writeFrame ptr hi save⟩
  intro i _ ih
  have base : t.getMem (frame i) = s.getMem (frame i) := by
    simpa using eq i ih 0 (.inl rfl)
  rw [listStart,listStart,base]

theorem Pool.store (pool : Pool s) (ptr : s.getReg .x4 = frame j)
    (lo : 2 ≤ j) (hi : j < 824) (room : n < cap j)
    (count : listEnd s j = listStart s j + 32*n) (e : Store s t u v n b) :
    Pool v ∧ BankFrame s v := by
  have base := (readStart s hi).symm.trans (pool j lo hi).1
  obtain ⟨low,high⟩ := allocation hi
  rw [← base,← walkCapacity lo] at high
  rw [← base] at low
  have slotN : (TopHash.slot s).toNat = listStart s j + 32*n := by
    rw [TopHash.slot,ptr,toNat_zext32,← count] <;> rfl
  have startN : (TopHash.start s).toNat = listStart s j := by
    rw [TopHash.start,ptr,toNat_zext32] <;> rfl
  have keep := store_mem_at (r := s) ptr hi room e slotN startN (by omega) (by omega)
  have fj := frame_nat (j := j) (by omega)
  have other (i : Nat) (ih : i < 824) (d : Nat) (hd : d < 64) (ne : i ≠ j ∨ d ≠ 0) :
      v.getMem (frame i + BitVec.ofNat 64 d) = s.getMem (frame i + BitVec.ofNat 64 d) := by
    have pos := frame_add_nat ih d hd
    apply keep
    · intro bad
      rw [bad,fj] at pos
      omega
    · unfold portArea; omega
    · unfold listArea; omega
  constructor
  · apply pool.atOffsets
    · intro i _ ih
      by_cases same : i = j
      · subst i
        obtain ⟨_,_,_,_,p,parsed,pslot,entry⟩ := e.saved
        have gt (q : Word) : t.getMem q = s.getMem q := by
          simp only [MachineState.getMem,e.mem]
        have slotT : TopHash.slot t = TopHash.slot s := by
          rw [TopHash.slot,TopHash.slot,e.frame,gt]
        have x4u : u.getReg .x4 = frame j := ((entry.kept .x4 (by decide)).trans
          (parsed.regs .x4 (by decide))).trans (e.frame.trans ptr)
        have uj : u.getMem (frame j) = s.getMem (frame j) := by
          rw [entry.mem _ (.inl (by rw [pslot,slotT,slotN,fj]; omega)),
            parsed.mem _ (.inr (by rw [fj]; omega)),gt]
        unfold listStart
        rw [← x4u,e.exit.start,x4u,uj]
      · have eq : v.getMem (frame i) = s.getMem (frame i) := by
          simpa using other i ih 0 (by decide) (.inl same)
        rw [listStart,listStart,eq]
    · exact fun i _ ih d hd => other i ih d (by omega) (.inr (by omega))
  · intro q lower _
    apply keep
    · rintro rfl; omega
    · unfold portArea; omega
    · unfold listArea; omega

#print axioms Pool.atOffsets
#print axioms Pool.write
#print axioms Pool.store
end Alias29.U2752.SignerLog.HT3Walk
