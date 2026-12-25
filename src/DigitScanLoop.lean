import DigitScanSteps

/-! The digit loop realizes the bounded scan for *any* rank. It can
skip the rest of the scan once the remaining buckets all have size
zero. No assumption about a successful search is used for the cost
bound. -/

namespace Alias29.U2752.DigitScan
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Uniform2752.Rank.WordScan
set_option autoImplicit false

variable {im : Image} {s u : MachineState} {a k width : Nat} {t : Table} {v d r : W}

/-- Every digit beyond the sum has an empty bucket. The pure scan
returns its final cursor and leaves the rank alone. -/
theorem beyond (t : Table) (r limit : W) (past : v.toNat < d.toNat)
    (endAt : d.toNat + k = limit.toNat) (small : limit.toNat ≤ 54) :
    scan (branch t v) k d r = (limit,r) := by
  induction k generalizing d with
  | zero =>
    have eq : d = limit := BitVec.eq_of_toNat_eq (by omega)
    rw [scan,eq]
  | succ k ih =>
    have next := digit_succ (show d.toNat < 54 by omega)
    have zero : branch t v d = 0 := if_neg (mt BitVec.le_def.mp (not_le.mpr past))
    rw [scan,zero,if_neg (by rw [BitVec.lt_def]; simp),sub_zero]
    exact ih (d := d+1#64) (by omega) (by omega)

/-- At the loop head the machine has spent four setup instructions
and seven per skipped digit. The two exits have different costs. -/
theorem loop (hc : CodeAt im s.pc code) (row : Readable s a t)
    (small : v.toNat < 436) (len : width ≤ 54) (limit : (s.getReg .x16).toNat = width)
    (live : Live s u a v d r) (pc : u.pc = entry s k)
    (fuel : d.toNat + k = width) (cursorBound : d.toNat ≤ v.toNat + 1) :
    let p := scan (branch t v) k d r
    ∃ w n, Steps im u n n w ∧ Output s w v p ∧ n + 4 + 7*d.toNat = cost v width p.1 := by
  induction k generalizing u d r with
  | zero =>
    have eq : d = s.getReg .x16 := BitVec.eq_of_toNat_eq (by omega)
    obtain ⟨w, path, out⟩ := exhaust hc live pc
    have final : Output s w v (d,r) := by rw [eq]; exact out
    refine ⟨w, 2, path, final, ?_⟩
    change 2+4+7*d.toNat = cost v width d
    rw [cost, if_neg (by omega), if_neg (by omega), min_eq_left (by omega)]
    omega
  | succ k ih =>
    have beginPc : u.pc = s.pc + 16#64 := pc
    obtain ⟨q, check, gate, ready⟩ := guard hc live beginPc
    by_cases le : d ≤ v
    · rw [if_pos le] at gate
      obtain ⟨x, test, cmp, state, value⟩ := probe hc ready gate row small le
      rw [scan]
      by_cases hit : r < branch t v d
      · rw [if_pos hit] at cmp ⊢
        obtain ⟨w, step, out⟩ := finish hc state cmp
        refine ⟨w, 4, (check.trans test).trans step, out, ?_⟩
        change 4+4+7*d.toNat = cost v width d
        rw [cost, if_pos (by omega)]
        rfl
      · rw [if_neg hit] at cmp ⊢
        have bound : d.toNat < 54 := by omega
        obtain ⟨y, move, entryPc, next⟩ := skip (k := k) hc state cmp value (by omega) bound
        have inc := digit_succ bound
        have dv := BitVec.le_def.mp le
        obtain ⟨w, n, tail, out, count⟩ := ih next entryPc (by omega) (by omega)
        refine ⟨w, 7+n, ((check.trans test).trans move).trans tail, out, ?_⟩
        rw [inc] at count
        exact (show 7+n+4+7*d.toNat = n+4+7*(d.toNat+1) by omega).trans count
    · rw [if_neg le] at gate
      have past := not_le.mp (mt BitVec.le_def.mpr le)
      have eq := beyond (k := k+1) t r (s.getReg .x16) past (by omega) (by omega)
      obtain ⟨w, step, out⟩ := exhaust hc ready gate
      rw [eq]
      refine ⟨w, 3, check.trans step, out, ?_⟩
      simp only [cost, limit]
      split_ifs <;> omega

/-- Aligned contiguous row, sum below 436, and width up to 54.
On exhaustion x18 equals the width and x13 holds modular subtraction.
On success the returned sum is an ordinary nonnegative difference. -/
theorem run (hc : CodeAt im s.pc code)
    (aligned : a % 8 = 0) (fits : a + 8*436 ≤ MEMORY_BYTES)
    (word : ∀ i (hi : i < 436), s.getMem (BitVec.ofNat 64 (a + 8*i)) = t[i])
    (base : s.getReg .x8 = BitVec.ofNat 64 a)
    (sum : s.getReg .x13 = v) (rank : s.getReg .x10 = r)
    (limit : (s.getReg .x16).toNat = width)
    (small : v.toNat < 436) (len : width ≤ 54) :
    let p := scan (branch t v) width 0 r
    let n := cost v width p.1
    ∃ w, Steps im s n n w ∧ Output s w v p ∧ n ≤ 384 := by
  obtain ⟨u, init, pc, live⟩ := start hc base sum rank limit
  obtain ⟨w, n, tail, out, count⟩ :=
    loop hc (readable aligned fits word) small len limit live pc (by simp) (by simp)
  simp only [show (0 : W).toNat = 0 from rfl, Nat.mul_zero, Nat.add_zero] at count
  have eq := (Nat.add_comm 4 n).trans count
  exact ⟨w, (init.trans tail).of_eq eq eq, out, cost_le _ _ _ len⟩

#print axioms beyond
#print axioms loop
#print axioms run
end Alias29.U2752.DigitScan
