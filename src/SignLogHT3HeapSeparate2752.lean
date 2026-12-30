import SignLogHT3HeapStart2752

/-! See SignLogHT3HeapReturn2752 and SignLogHT3HeapCost2752. -/
namespace Alias29.U2752.Top.Mem.SignerHeap
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open HT3.Frames (addr lists capacity)
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {j i off : Nat} {p : Word} {s t : MachineState} {H G : Heap}

def Outside (j : Nat) (p : Word) := Away j p ∧ p ≠ frameAt j 24

def Same (j : Nat) (s t : MachineState) :=
  ∀ p, Outside j p → t.getMem p = s.getMem p

theorem protected_out (g : Protected p) (lo : 2 ≤ j) (hi : j < 824) : Outside j p := by
  refine ⟨protected_away g lo hi,?_⟩
  rintro rfl
  rcases g with (l|m|h)|e
  · have := frame_nat hi (show 24 < 64 by decide); omega
  · have := frame_nat hi (show 24 < 64 by decide); omega
  · have := frame_nat hi (show 24 < 64 by decide); omega
  · have := congrArg BitVec.toNat e
    rw [frame_nat hi (by decide)] at this
    change 0x92000 + 64*j + 24 = 0xb2000 at this
    omega

theorem frame_out (hj : j < 824) (hi : i < 824) (ne : i ≠ j) (ofst : off+8 ≤ 64) :
    Outside j (frameAt i off) := by
  have f := frame_nat hi (show off < 64 by omega)
  have low := lists_lo' hj
  have out := out_eq j hj
  refine ⟨⟨frame_not_writes hi hj (by omega) (.inl ne),by omega,by omega⟩,?_⟩
  intro e
  have := congrArg BitVec.toNat e
  rw [f,frame_nat hj (by decide)] at this
  omega

theorem after_out (hj : j < 824) (ge : outAt j + 4 * capacity j ≤ p.toNat) :
    Outside j p := by
  have low := lists_lo' hj
  have out := out_eq j hj
  refine ⟨⟨far_not_writes hj (by omega),.inr (by omega),.inr ge⟩,?_⟩
  rintro rfl
  have := frame_nat hj (show 24 < 64 by decide)
  omega

theorem before_out (hj : j < 824) (lt : i < j) (own : Own i (capacity i) p) :
    Outside j p := by
  have hi : i < 824 := by omega
  have lo := lists_lo' hi
  have base := lists_lo' hj
  have sep := out_before_lists lt hj
  have x := out_eq i hi
  have y := out_eq j hj
  have f := own_far hi (by omega : capacity i ≤ 2 * capacity i) own
  refine ⟨⟨not_writes_nat hj (by omega) (by omega) (.inl (by omega)),by omega,by omega⟩,?_⟩
  rintro rfl
  have := frame_nat hj (show 24 < 64 by decide)
  omega

theorem Same.pending (eq : Same j s t) (lo : 2 ≤ j) (hi : j < 824)
    (pending : PendingOutputs s j) : PendingOutputs t (j-1) := by
  intro i l h
  exact (pending i l (by omega)).copy
    (eq _ (frame_out hi (by omega) (by omega) (by decide)))
    (eq _ (frame_out hi (by omega) (by omega) (by decide)))

theorem Same.finished (eq : Same j s t) (hi : j < 824)
    (fin : FinishedFrames s H j) : FinishedFrames t H j := by
  intro i lt bound
  apply (fin i lt bound).keep bound
  · exact fun off h => eq _ (frame_out hi bound (by omega) h)
  · intro p hp
    have := out_before_lists lt bound
    exact eq p (after_out hi (by omega))

theorem Same.publish (eq : Same j s t) (hi : j < 824)
    (fin : FinishedFrames s H j) (done : FinishedFrame t j (G j)) (ch : Completed H j G) :
    FinishedFrames t G (j-1) :=
  fin.advance done (fun i lt _ => ch.other i (by omega))
    (fun _ lt bound _ h => eq _ (frame_out hi bound (by omega) h))
    (fun _ hp => eq _ (after_out hi hp))

#print axioms protected_out
#print axioms frame_out
#print axioms after_out
#print axioms before_out
#print axioms Same.pending
#print axioms Same.finished
#print axioms Same.publish
end Alias29.U2752.Top.Mem.SignerHeap
