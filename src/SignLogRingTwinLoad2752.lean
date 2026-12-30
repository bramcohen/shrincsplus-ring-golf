import SignRingColumns2752
import SignLogRingTwinChain2752
import SignLogRingLaunch2752

/-! Both child loads read only active triples in the preceding buffer.
See SignLogRingComparison2752.md. -/
namespace Alias29.U2752.Signer.Scan.RingRows.Twin
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open LogCharge (Gathered source)
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1400000

def BufferEq (p : Word) (n : ℕ) (s t : MachineState) : Prop :=
  ∀ i, i < n → ∀ a, Lane (source p i) a → Agree s t a

variable {s t u v : MachineState} {i j d n : ℕ} {p : Word}

theorem source_ok (base : Buffer p) (hi : i < 2049) : Room (source p i) := base.room hi

theorem BufferEq.move (old : BufferEq p n s t) (keep : Retain s t u v)
    (base : Buffer p) (size : n ≤ 2049) : BufferEq p n u v :=
  fun i hi a lane => keep a (lane.large (source_ok base (by omega))) (old i hi a lane)

theorem indices (hi : i < width d j) :
    2*i%2049 < width d (j+1) ∧ (2*i+1)%2049 < width d (j+1) := by
  unfold width at hi ⊢
  rw [show d+(j+1)+1 = (d+j+1)+1 by omega,pow_succ]
  have bound := (lt_min_iff.mp hi).1
  exact ⟨lt_min (lt_of_le_of_lt (Nat.mod_le _ _) (by omega)) (Nat.mod_lt _ (by decide)),
    lt_min (lt_of_le_of_lt (Nat.mod_le _ _) (by omega)) (Nat.mod_lt _ (by decide))⟩

structure Children (s t : MachineState) : Prop extends Value s t where
  r16 : t.getReg .x16 = s.getReg .x16
  r17 : t.getReg .x17 = s.getReg .x17
  r18 : t.getReg .x18 = s.getReg .x18

theorem gathered (l : Gathered i s u) (r : Gathered i t v)
    (src : t.getReg .x19 = s.getReg .x19) (rad : t.getReg .x3 = s.getReg .x3)
    (data : BufferEq (s.getReg .x19) (width d (j+1)) s t) (hi : i < width d j) :
    Children u v := by
  obtain ⟨a,b⟩ := indices hi
  refine ⟨⟨?_,?_,?_,r.radix.trans (rad.trans l.radix.symm)⟩,?_,?_,?_⟩
  · rw [r.r13,l.r13,src]
    exact data _ a _ (.inl (BitVec.add_zero _).symm)
  · rw [r.r14,l.r14,src]
    exact data _ a _ (.inr (.inl rfl))
  · rw [r.r15,l.r15,src]
    exact data _ a _ (.inr (.inr rfl))
  · rw [r.r16,l.r16,src]
    exact data _ b _ (.inl (BitVec.add_zero _).symm)
  · rw [r.r17,l.r17,src]
    exact data _ b _ (.inr (.inl rfl))
  · rw [r.r18,l.r18,src]
    exact data _ b _ (.inr (.inr rfl))

#print axioms source_ok
#print axioms BufferEq.move
#print axioms indices
#print axioms gathered
end Alias29.U2752.Signer.Scan.RingRows.Twin
