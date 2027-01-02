import SignHalfUpper2752

/-! HT0 specializes the shared half decoder to width 54 and 21 output slots. -/

namespace Alias29.U2752.Signer.HalfDecode
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.Images.Dp
open Uniform2752.Rank (ways half seek seek_spec ways_eq by_digit)
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def ptr (n j : Nat) := BitVec.ofNat 64 (0x28200 + n*8192 + j*8)
def count (n j : Nat) := ways (fun _ : Fin n => 54) j

def Table (s : MachineState) : Prop :=
  ∀ k : Nat, k ≤ 11 → ∀ j : Nat, j ≤ 435 → (s.getMem (ptr k j)).toNat = count k j

def block (k sum d : Nat) := if d ≤ sum then count k (sum-d) else 0

theorem row (k sum : Nat) :
    count (k+1) sum = ∑ i ∈ Finset.range 54, block k sum i := by
  rw [count,ways_eq,by_digit]
  rfl

theorem Table.keep {s t : MachineState} (h : Table s) (same : ∀ a, t.getMem a = s.getMem a) :
    Table t := fun k hk j hj => by rw [same]; exact h k hk j hj

/-- Shared call on a valid rank. Both instructions and cycles equal the
linear bound, including initialization and return. -/
theorem run (s : MachineState) (n sum rank out : Nat)
    (hn : n ≤ 11) (pos : 0 < n) (hs : sum ≤ 435) (valid : rank < count n sum)
    (low : 0x42000 ≤ out) (high : out+8*n ≤ 0x420a8) (aligned : out % 8 = 0)
    (h : Table s) (pc : s.pc = 0x20b0)
    (r : s.getReg .x10 = BitVec.ofNat 64 rank) (p : s.getReg .x11 = ptr n sum)
    (dst : s.getReg .x13 = BitVec.ofNat 64 out) (len : s.getReg .x14 = BitVec.ofNat 64 n)
    (ret : (s.getReg .x1).toNat % 2 = 0) :
    ∃ t, Steps program s (10*n+5*sum+2) (10*n+5*sum+2) t ∧ t.pc = s.getReg .x1 ∧
      t.getReg .x13 = BitVec.ofNat 64 (out+8*n) ∧ t.getReg .x14 = 0 ∧
      (∀ i : Fin n, (t.getMem (BitVec.ofNat 64 (out+i.val*8))).toNat =
        half (fun _ : Fin n => 54) sum rank i) ∧
      (∀ a : Word, a.toNat < out ∨ out+8*n ≤ a.toNat → t.getMem a = s.getMem a) ∧
      (∀ r : Reg, r ∈ [.x1,.x2,.x9,.x19,.x31] → t.getReg r = s.getReg r) := by

  have small : rank < 2^64 := by
    rw [← h n hn sum hs] at valid
    exact valid.trans (BitVec.isLt _)
  exact HalfUpper.run 0x28000 54 (.inr rfl) s n sum rank out (fun _ => 54) (fun _ _ => rfl)
    hn pos hs valid small low (by omega) aligned h pc r p dst len ret

def Half : Prop :=
  ∀ (s : MachineState) (n sum rank out : Nat),
    n ≤ 11 → 0 < n → sum ≤ 435 → rank < count n sum →
    0x42000 ≤ out → out + 8*n ≤ 0x420a8 → out % 8 = 0 →
    Table s → s.pc = 0x20b0 → s.getReg .x10 = BitVec.ofNat 64 rank →
    s.getReg .x11 = ptr n sum → s.getReg .x13 = BitVec.ofNat 64 out →
    s.getReg .x14 = BitVec.ofNat 64 n → (s.getReg .x1).toNat % 2 = 0 →
    ∃ t k c, Steps program s k c t ∧ c ≤ 10*n + 5*sum + 2 ∧ t.pc = s.getReg .x1 ∧
      t.getReg .x13 = BitVec.ofNat 64 (out+8*n) ∧ t.getReg .x14 = 0 ∧
      (∀ i : Fin n, (t.getMem (BitVec.ofNat 64 (out+i.val*8))).toNat =
        half (fun _ : Fin n => 54) sum rank i) ∧
      (∀ a : Word, a.toNat < out ∨ out+8*n ≤ a.toNat → t.getMem a = s.getMem a) ∧
      (∀ r : Reg, r ∈ [.x1,.x2,.x9,.x19,.x31] → t.getReg r = s.getReg r)

/-- Caller form with an existential cost. -/
theorem decode : Half := by
  intro s n sum rank out hn pos hs valid low high aligned h pc r p dst len ret
  obtain ⟨t,steps,rest⟩ := run s n sum rank out hn pos hs valid low high aligned h pc r p dst len ret
  exact ⟨t,_,_,steps,le_rfl,rest⟩

end Alias29.U2752.Signer.HalfDecode
