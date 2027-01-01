import SignLogBootInventory2752

/-! Row-local inventory induction. See SignLogBootOccupied2752.md. -/
namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Layout (start mono aligned walkCapacity)
open HT3.Frames (capacity)
open TopBatch (read w)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

variable {s t : MachineState} {j k : Nat} {p : Word}

def Payload (s t : MachineState) (j : Nat) (p : Word) : Prop :=
  (Signer.TopTokens.child (t.getMem p) (t.getMem (p+8))).toNat < 131 * 2^120 ∧
  (412 ≤ j → (extractWord32 (t.getMem (p+16)) 0).toNat < 5) ∧
  (j < 412 → ∀ b, b < 2 → InList s (2*j+b) (Signer.SaveTop.ptr (t.getMem (p+16)) b))

structure RowStep (s t : MachineState) (j : Nat) : Prop where
  grow : listEnd s j ≤ listEnd t j
  extent : listEnd t j ≤ listStart t j + 64 * cap j
  used : read t (node j+52) ≤ read t (node j+56)
  outputs : OutputsAt t j
  data : ∀ p, InList t j p → Payload s t j p

theorem Pool.first (pool : Pool s) (lo : 2 ≤ j) (hi : j < 824) :
    listStart s j = start j := (readStart s hi).symm.trans (pool j lo hi).1

theorem Pool.sameStart (a : Pool s) (b : Pool t) (lo : 2 ≤ j) (hi : j < 824) :
    listStart t j = listStart s j := (b.first lo hi).trans (a.first lo hi).symm

theorem Inventory.rebuild (a : Inventory s) (pool : Pool t)
    (step : ∀ j, 2 ≤ j → j < 824 → RowStep s t j) : Inventory t := by
  refine ⟨pool,?_,?_,?_,fun j lo hi => (step j lo hi).extent,
    fun j lo hi => (step j lo hi).used,fun j lo hi => (step j lo hi).outputs⟩
  · intro j lo hi
    obtain ⟨low,align,_⟩ := a.lists j lo hi
    have endBound := (step j lo hi).extent
    rw [pool.first lo hi,walkCapacity lo] at endBound
    have top := (allocation hi).2
    rw [a.pool.sameStart pool lo hi]
    exact ⟨low,align,by unfold MEMORY_BYTES; omega⟩
  · intro j lo hi p hp b hb
    obtain ⟨i,pos,room⟩ := ((step j lo (by omega)).data p hp).2.2 hi b hb
    have grow := (step (2*j+b) (by omega) (by omega)).grow
    refine ⟨i,?_,?_⟩ <;> rw [a.pool.sameStart pool (by omega) (by omega)] <;> omega
  · intro j lo hi p hp
    have ok := (step j lo hi).data p hp
    exact ⟨ok.1,ok.2.1⟩

theorem Inventory.oldPayload (a : Inventory s) (lo : 2 ≤ j) (hi : j < 824)
    (mem : InList s j p)
    (same : ∀ k : Word, k = 0 ∨ k = 8 ∨ k = 16 → t.getMem (p+k) = s.getMem (p+k)) :
    Payload s t j p := by
  have zero := same 0 (.inl rfl)
  rw [BitVec.add_zero] at zero
  unfold Payload
  rw [zero,same 8 (.inr (.inl rfl)),same 16 (.inr (.inr rfl))]
  exact ⟨(a.values j lo hi p mem).1,(a.values j lo hi p mem).2,
    fun h => a.records j lo h p mem⟩

theorem Inventory.outputsKeep (a : Inventory s) (pool : Pool t) (lo : 2 ≤ j) (hi : j < 824)
    (grow : listEnd s j ≤ listEnd t j)
    (used : read t (node j+52) = read s (node j+52))
    (same : ∀ q : Word, start j + 64*capacity j ≤ q.toNat →
      q.toNat < start j + 68*capacity j → t.getMem q = s.getMem q) : OutputsAt t j := by
  have out := (pool j lo hi).2.1.trans (a.pool j lo hi).2.1.symm
  intro i lt
  rw [out,used] at lt
  have bound := a.used j lo hi
  have first := (a.pool j lo hi).2.1
  have last := (a.pool j lo hi).2.2
  have upper := (allocation hi).2
  have al := aligned j
  have eq : read t (read s (node j+48)+4*i) = read s (read s (node j+48)+4*i) := by
    apply read_of_word
    apply same <;> rw [align_nat (by omega)] <;> omega
  obtain ⟨k,pos,room⟩ := a.outputs j lo hi i lt
  rw [out,eq]
  refine ⟨k,?_,?_⟩ <;> rw [a.pool.sameStart pool lo hi] <;> omega

theorem Inventory.unchanged (a : Inventory s) (pool : Pool t) (lo : 2 ≤ j) (hi : j < 824)
    (hdr : t.getMem (frame j) = s.getMem (frame j))
    (used : read t (node j+52) = read s (node j+52))
    (same : ∀ q : Word, start j ≤ q.toNat → q.toNat < start j + 68*capacity j →
      t.getMem q = s.getMem q) : RowStep s t j := by
  have endEq : listEnd t j = listEnd s j := by unfold listEnd; rw [hdr]
  have startEq := a.pool.sameStart pool lo hi
  refine ⟨endEq.ge,by rw [endEq,startEq]; exact a.extent j lo hi,
    by rw [used,(pool j lo hi).2.2,← (a.pool j lo hi).2.2]; exact a.used j lo hi,
    a.outputsKeep pool lo hi endEq.ge used (fun q l h => same q (by omega) h),?_⟩
  intro p hp
  unfold InList at hp
  rw [startEq,endEq] at hp
  apply a.oldPayload lo hi hp
  obtain ⟨i,pos,room⟩ := hp
  have limit := a.extent j lo hi
  rw [walkCapacity lo] at limit
  have first := a.pool.first lo hi
  have upper := (allocation hi).2
  intro k hk
  have small : k.toNat ≤ 16 := by rcases hk with rfl|rfl|rfl <;> decide
  apply same <;> rw [BitVec.toNat_add_of_lt (by omega)] <;> omega

theorem Inventory.write {x : Word} (a : Inventory s) (ptr : s.getReg .x4 = frame j)
    (hi : j < 824) (save : TopSeek.Write s t x) : Inventory t := by
  apply a.rebuild (a.pool.write ptr hi save).1
  intro k lo hk
  have keep (q : Word) (ne : q.toNat ≠ node j + 24) : t.getMem q = s.getMem q := by
    apply save.keep
    rw [stateAddr_frame ptr]
    rintro rfl
    rw [frame_add_nat hi 24 (by decide)] at ne
    exact ne rfl
  apply a.unchanged (a.pool.write ptr hi save).1 lo hk
  · apply keep; rw [frame_nat (by omega)]; unfold node; omega
  · apply read_of_word
    apply keep
    rw [align_nat (by unfold node; omega)]
    unfold node
    omega
  · intro q low _
    have := (allocation hk).1
    apply keep
    unfold node
    omega

#print axioms Pool.first
#print axioms Pool.sameStart
#print axioms Inventory.rebuild
#print axioms Inventory.oldPayload
#print axioms Inventory.outputsKeep
#print axioms Inventory.unchanged
#print axioms Inventory.write
end Alias29.U2752.SignerLog.HT3Walk

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open HT3.Launch.Layout (start mono aligned walkCapacity)
open HT3.Frames (capacity)
open TopBatch (read w)
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {s t : MachineState} {j a n d : Nat} {b : Word}

def OutsideRow (s t : MachineState) (j : Nat) : Prop :=
  ∀ q : Word, 0x92000 ≤ q.toNat →
    (q.toNat + 8 ≤ node j ∨ node j + 64 ≤ q.toNat) →
    (q.toNat + 8 ≤ start j ∨ start j + 68*capacity j ≤ q.toNat) →
    t.getMem q = s.getMem q

theorem Inventory.oneRow (inv : Inventory s) (pool : Pool t) (lo : 2 ≤ j) (hi : j < 824)
    (keep : OutsideRow s t j) (row : RowStep s t j) : Inventory t := by
  apply inv.rebuild pool
  intro k kl kh
  by_cases eq : k = j
  · subst k; exact row
  have low := (allocation hi).1
  have low' := (allocation kh).1
  apply inv.unchanged pool kl kh
  · apply keep <;> rw [frame_nat (by omega)] <;> (try unfold node) <;> omega
  · apply read_of_word
    apply keep <;> rw [align_nat (by unfold node; omega)] <;> (try unfold node) <;> omega
  · intro q l h
    apply keep
    · omega
    · unfold node; omega
    · rcases lt_or_gt_of_ne eq with lt|gt
      · have sep := mono (show k+1 ≤ j from lt)
        rw [start] at sep
        have bound : 2 ≤ capacity k := by
          rw [← walkCapacity kl]; unfold cap; split_ifs <;> omega
        omega
      · have sep := mono (show j+1 ≤ k from gt)
        rw [start] at sep
        omega

theorem Inventory.tip (inv : Inventory s) (lo : 2 ≤ j) (hi : j < 824) (count : n ≤ cap j)
    (input : TopBatch.Tip s (node j) a n d)
    (done : TopBatch.FinishedTip b s t (node j) a n d) : Inventory t := by
  have pool := (inv.pool.tip lo hi input done).1
  have out := input.out.symm.trans (inv.pool j lo hi).2.1
  rw [walkCapacity lo] at count
  have low := (allocation hi).1
  have high := (allocation hi).2
  refine inv.oneRow pool lo hi ?_ ?_
  · intro q l f away
    exact done.mem q (by omega) (by omega)
  have hdr : t.getMem (frame j) = s.getMem (frame j) := by
    apply done.mem <;> rw [frame_nat (by omega)] <;> (try unfold node) <;> omega
  have endEq : listEnd t j = listEnd s j := by unfold listEnd; rw [hdr]
  have startEq := inv.pool.sameStart pool lo hi
  refine ⟨endEq.ge,by rw [endEq,startEq]; exact inv.extent j lo hi,?_,
    outputsTip inv.pool lo hi input done,?_⟩
  · rw [done.used,(pool j lo hi).2.2]
    have len := survivors_le (TopBatch.tipItems s a n)
    rw [TopBatch.item_count] at len
    omega
  · intro p hp
    unfold InList at hp
    rw [startEq,endEq] at hp
    apply inv.oldPayload lo hi hp
    obtain ⟨i,pos,room⟩ := hp
    have limit := inv.extent j lo hi
    rw [walkCapacity lo] at limit
    have first := inv.pool.first lo hi
    intro k hk
    have small : k.toNat ≤ 16 := by rcases hk with rfl|rfl|rfl <;> decide
    apply done.mem <;> rw [BitVec.toNat_add_of_lt (by omega)]
    · unfold node; omega
    · omega

#print axioms Inventory.oneRow
#print axioms Inventory.tip
end Alias29.U2752.SignerLog.HT3Walk
