import SignLogHT3WalkRun2752

/-!
The start of the HT3 first pass and the bound on its measure
(docs/reduction/HT3FirstPassWalk2752.md, "Lazy schedule and control invariant" and "Accounting").

* `Inv.start` : the builder's state (seek on frame 256, tip 512 holding one record, STEP 256 = 1,
  every other count and STEP zero, no saved cursor) satisfies `Inv` at `seek 256`. The
  hypotheses are the facts `SignLogHT3Adapter2752` proves from `Loaded`.
* `mu_le` : under `Inv`, `mu ≤ 698,789,090` (`phi0 + 220 · Σ stepCap + 212`).
* `beta_le` : at most `Σ cap = 59,570` record blocks remain, whatever the counts.
-/
set_option autoImplicit false

namespace Alias29.U2752.SignerLog.HT3Walk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base

variable {b : Word} {r s : MachineState} {M : Nat → Nat} {c st : Nat → Nat} {cur : Nat → Word}

theorem cap_pos (j : Nat) : 1 ≤ cap j := by
  unfold cap; split_ifs <;> omega

theorem start_path (hst : ∀ j, st j = if j = 256 then 1 else 0) : OnPath st 256 := by
  intro i hi
  have small : i < 8 := by
    by_contra h
    have : 512 ≤ 2^(i+1) := by
      calc 512 = 2^9 := by norm_num
        _ ≤ 2^(i+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have : 256 / 2^(i+1) = 0 := Nat.div_eq_of_lt (by omega)
    omega
  interval_cases i <;> simp [hst, drawChild]

theorem Inv.start (shape : Shape s M)
    (hc : ∀ j, c j = if j = 512 then 1 else 0) (hst : ∀ j, st j = if j = 256 then 1 else 0)
    (heap : Heap s s c st (fun _ => 0)) (pc : s.pc = b)
    (x4 : s.getReg .x4 = frame 256) (x6 : s.getReg .x6 = frame 1) (x7 : s.getReg .x7 = 0)
    (ports : TopHash.Ports s) :
    Inv b s M (.seek 256) s c st (fun _ => 0) := by
  refine ⟨shape, heap, fun _ _ => rfl, x6, ports, x7, pc, x4,
    ⟨by simp only [Point.frame]; omega, by simp only [Point.frame]; omega, (fun _ h => by cases h)⟩,
    start_path hst, ?_, rfl, ?_, (fun _ h => by cases h), ?_⟩
  · intro a ha
    have lt := ha.lt
    refine ⟨rfl, fun _ => ?_⟩
    rw [hc, if_neg (by simp only [Point.frame] at lt; omega)]
    exact cap_pos a
  · intro j j1 j2 _
    refine ⟨?_, (fun _ => ?_), (fun h => absurd rfl h)⟩
    · rw [hc, hst]; unfold otherChild owed
      by_cases e : j = 256
      · subst e; simp
      · rw [if_neg e, if_neg (by omega)]
    · rw [hc, hst]; unfold drawChild
      by_cases e : j = 256
      · subst e; simp
      · rw [if_neg e, if_neg (by omega)]
  · intro j j1 j2 p hp
    obtain ⟨i, _, room⟩ := hp
    have f := heap.finish j j1 (by omega)
    have st0 := heap.start j (by omega) (by omega)
    rw [hc, if_neg (by omega)] at f
    rw [st0, f] at room; omega

def stepCapTotal : Nat := ∑ j ∈ joins, stepCap j

theorem stepCapTotal_eq : stepCapTotal = 59981 := by decide +kernel

theorem stepCap_sum : ∑ j ∈ joins, stepCap j = 59981 := stepCapTotal_eq

theorem joinCost_le {j x : Nat} (hx : x < stepCap j) (y : Word) :
    joinCost r j x y ≤ stepLeft (stepCap j) x + 220 * stepCap j := by
  unfold joinCost
  have m := stepSum_mono (Nat.succ_le_of_lt hx)
  unfold stepLeft
  rw [stepSum_succ] at m
  by_cases h : y = 0
  · simp only [h, if_true, Nat.add_zero]; omega
  · simp only [h, if_false]
    rw [stepSum_succ]
    have : owed x ≤ x / 2 + 1 := by unfold owed; omega
    unfold stepCost at m ⊢
    omega

theorem mu_le {p : Point} (inv : Inv b r M p s c st cur) : mu r p c st cur ≤ 698789090 := by
  have each : ∀ j ∈ joins, joinCost r j (st j) (cur j) ≤ stepLeft (stepCap j) (st j) + 220 * stepCap j := by
    intro j hj
    obtain ⟨j1, j2⟩ := Finset.mem_Ico.mp hj
    have o2 : 2 ≤ otherChild j (st j) := by unfold otherChild; omega
    have o3 : otherChild j (st j) < 824 := by unfold otherChild; omega
    -- the other child's count is `owed` for every join except the parent of a resume point
    have other : owed (st j) ≤ cap (otherChild j (st j)) := by
      rcases Classical.em (∃ k, p = .resume k ∧ j = k/2) with e | e
      · obtain ⟨k, rfl, rfl⟩ := e
        rw [← (inv.received k rfl).other]; exact inv.heap.bound _ o2 o3
      · push_neg at e
        rw [← (inv.joinOk j j1 j2 (fun k h => e k h)).other]; exact inv.heap.bound _ o2 o3
    exact joinCost_le (step_lt_cap j2 other) _
  have sum := Finset.sum_le_sum each
  have split : ∑ j ∈ joins, (stepLeft (stepCap j) (st j) + 220 * stepCap j) =
      (∑ j ∈ joins, stepLeft (stepCap j) (st j)) + 220 * stepCapTotal := by
    unfold stepCapTotal; rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [split] at sum
  have total := stepCapTotal_eq
  have ph := phi_le c st
  rw [phi0_eq] at ph
  have cr : credit p ≤ 212 := by
    cases p with
    | seek k => exact seekCredit_le k
    | resume k => simp [credit]
  unfold phi at ph
  unfold mu
  omega

def capTotal : Nat := ∑ j ∈ nodes, cap j

theorem capTotal_eq : capTotal = 59570 := by decide +kernel

theorem beta_le (c : Nat → Nat) : beta c ≤ 59570 := by
  rw [← capTotal_eq]; unfold beta capTotal
  exact Finset.sum_le_sum fun j _ => Nat.sub_le _ _

#print axioms beta_le
#print axioms Inv.start
#print axioms mu_le

end Alias29.U2752.SignerLog.HT3Walk
