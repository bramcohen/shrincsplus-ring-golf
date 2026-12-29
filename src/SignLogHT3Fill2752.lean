import HT3PendingLoop2752

/-! See docs/reduction/SignLogHT3Fill2752.md. Adapted from HT3PendingLoop2752. -/
namespace Alias29.U2752.HT3.PendingRead
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open TopBatch (Items read w small survivors read_congr)
open TopCombine (loc)
open Before (AtTwo Counts)
set_option autoImplicit false
set_option maxRecDepth 7500
set_option maxHeartbeats 1900000

variable {s t u v : MachineState} {im : Image} {b ra : Word}
variable {z : Counts} {n i j : Nat}
open Keygen.RootPackets (Pair Nodes)
open TopHash

theorem priced_reply {i m : Nat} (code : Matched.Blocks im b) (pc : s.pc = loc b 240) (pair : PairReady s)
    (h : Matched.Table s i m) (a : BitVec 256) :
    ∃ t k, Steps im (writeHash (pairState s (loc b 206)) a) k (k+18) t ∧
      k ≤ 7*i+37 ∧ Matched.Inserted b s t a i m := by
  have here : s.pc = loc b 206 + 136 := by rw [pc,loc,loc,BitVec.add_assoc]; rfl
  obtain ⟨parse,atStore,parsed⟩ := pair.reply code.hash here a
  obtain ⟨space,pos,md⟩ := h.space.move parsed.toFrame
  have stores := space.steps code.hash atStore
  let r := stored (pairResult s (loc b 206) a) (loc b 206)
  have f : Matched.Fresh s r a i m :=
    Matched.fresh h ⟨_,parsed,pos,parsed.entry space h.fit (md.trans h.modEq) _⟩
  have scan : r.pc = loc b 283 := by
    change loc b 206 + 308 = _
    rw [loc,loc,BitVec.add_assoc]; rfl
  obtain ⟨u,k,twins,le,done⟩ := f.layout.run code.twins scan
  exact ⟨u,29+k,((parse.trans stores).trans twins).of_eq rfl
    (by omega),by omega,Matched.insert h f done⟩


#print axioms priced_reply
end Alias29.U2752.HT3.PendingRead

namespace Alias29.U2752.HT3.FixedBatch.Slot
set_option autoImplicit false

def fill (cap n : Nat) := ∑ i ∈ Finset.Ico n cap, (7*i+51)

theorem fill_step {cap n : Nat} (lt : n < cap) :
    fill cap n = 7*n+51 + fill cap (n+1) := by
  have eq : Finset.Ico n cap = insert n (Finset.Ico (n+1) cap) := by
    ext i
    simp only [Finset.mem_Ico,Finset.mem_insert]
    omega
  unfold fill
  rw [eq,Finset.sum_insert (by simp)]

theorem fill_le {cap : Nat} (hi : cap ≤ 7183) (n : Nat) :
    fill cap n ≤ 50332*(cap-n) := by
  unfold fill
  calc
    _ ≤ ∑ _ ∈ Finset.Ico n cap, (50332 : Nat) := by
      apply Finset.sum_le_sum
      intro i a
      have := (Finset.mem_Ico.mp a).2
      omega
    _ = _ := by rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul, Nat.mul_comm]

theorem fill_total (cap n : Nat) : 2 * fill cap n ≤ cap * (7*cap+95) := by
  have le : fill cap n ≤ ∑ i ∈ Finset.range cap, (7*i+51) := by
    apply Finset.sum_le_sum_of_subset
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  refine (Nat.mul_le_mul_left 2 le).trans (le_of_eq ?_)
  clear le
  induction cap with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ,Nat.mul_add,ih]
    ring

#print axioms fill_total
#print axioms fill_step
#print axioms fill_le
end Alias29.U2752.HT3.FixedBatch.Slot
