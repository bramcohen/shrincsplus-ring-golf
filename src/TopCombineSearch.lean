import TopCombineWalk

/-! Starting at left_out, execute until the first matching pair of
child labels or branch to filter when no such pair exists. -/

namespace Alias29.U2752.TopCombine
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 1000000

variable {im : Image} {base : Word} {s t u : MachineState} {m n i j : Nat}

structure First (s : MachineState) (m n i j : Nat) : Prop where
  left : i < m
  right : j < n
  rows : NoRows s i n
  cols : ∀ k < j, ¬ Match s i k
  hit : Match s i j

theorem choose (s : MachineState) (m n : Nat) :
    NoRows s m n ∨ ∃ i j, First s m n i j := by
  classical
  by_cases hit : ∃ i < m, ∃ j < n, Match s i j
  · obtain ⟨hi, pair⟩ := Nat.find_spec hit
    obtain ⟨hj, eq⟩ := Nat.find_spec pair
    right
    exact ⟨_, _, hi, hj,
      fun i h j k e => Nat.find_min hit h ⟨lt_trans h hi, j, k, e⟩,
      fun j h e => Nat.find_min pair h ⟨lt_trans h hj, e⟩, eq⟩
  · exact .inl (fun i hi j hj e => hit ⟨i, hi, j, hj, e⟩)

def pairCost (n i j : Nat) := (8*n+6)*i + (2+8*j) + 8

theorem search (c : Code im base) (pc : s.pc = loc base 322) (h : Lists s m n) :
    ∃ t k, Steps im s k k t ∧ k ≤ (8*n+6)*m+1 ∧ Outer s t ∧
      ((NoRows s m n ∧ k = (8*n+6)*m+1 ∧ t.pc = loc base 351 ∧ t.getReg .x29 = lp s m) ∨
       ∃ i j, First s m n i j ∧ k = pairCost n i j ∧ t.pc = loc base 332 ∧
         t.getReg .x29 = lp s i ∧ t.getReg .x31 = rp s (j+1) ∧
         t.getReg .x17 = ptr s (lp s i) ∧ t.getReg .x18 = ptr s (rp s j)) := by
  rcases choose s m n with none | ⟨i,j,hit⟩
  · obtain ⟨u, st, here, a, pos⟩ := rows c pc h le_rfl none
    have done : leftMore u = false := by
      rw [leftMore, pos, a.limit]
      exact h.left.done
    exact ⟨_, _, st.trans (end_left c here done), le_rfl, ⟨⟨a.regs,a.mem⟩,a.mode,a.kids,a.limit⟩,
      .inl ⟨none, rfl, rfl, pos⟩⟩
  · obtain ⟨u, st, here, a, pos⟩ := rows c pc h hit.left.le hit.rows
    obtain ⟨v, walk, next, pair⟩ := columns c here h hit.left hit.right.le a pos hit.cols
    obtain ⟨t, run, b, l, r, dest⟩ := column c next h hit.left hit.right pair
    have target := (dest.resolve_right (fun x => x.1 hit.hit)).2
    have bound := Nat.mul_le_mul_left (8*n+6) (show i+1 ≤ m from hit.left)
    rw [Nat.mul_succ] at bound
    have hj := hit.right
    exact ⟨t, _, (st.trans walk).trans run, by omega, b.toOuter,
      .inr ⟨i, j, hit, rfl, target, b.left, b.right, l, r⟩⟩

end Alias29.U2752.TopCombine
