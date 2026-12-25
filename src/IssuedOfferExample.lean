import IssuedOfferPrices

/-! A strict separation using the real scan on each layer. Charge one
additional block if the scan finishes before the offer cap and zero if
it uses every offer. This illustrative accounting rule makes the group
with prior cost zero exceptionally expensive. -/

namespace Alias29.SignRetry.PaidLoop.Allowance.Delay
open ShrincsGolf Alias29.Contest Finset
open Uniform2752.Bridge (strict gates_strict)
open Uniform2752.CountScreen
open Uniform2752.CarryPath (offered selected)
open Uniform2752.Offers (spent)
open Uniform2752.Offers.Issued (reward selected_sub selected_mass)
open Uniform2752.OfferScan renaming visit → scan
open scoped BigOperators
noncomputable section
set_option autoImplicit false

local notation "R" => blockRate BUDGET_SIGN
variable {X : Type} [DecidableEq X] (m s : Finset X)

def result (n k : Nat) (t : Fin n → X) : Decision Unit :=
  if exhausted (scan m s) n k () t then .retry () else .issue

def prior (n k : Nat) (t : Fin n → X) := if spent m s n k t = n then 0 else 1

private def pay (n _ : Nat) (_ : X) : ℝ := if n ≤ 1 then 1 else R

private theorem law (n k : Nat) (t : Fin n → X) :
    weight (result m s n k) (prior m s n k) t = reward m s pay n k t := by
  induction n generalizing k with
  | zero => simp [weight, result, exhausted, issued, reward]
  | succ n ih =>
    cases k with
    | zero => simp [weight, result, exhausted, issued, reward]
    | succ k =>
      let u := fun j : Fin n => t j.succ
      have eq (l) := ih l u
      simp only [weight, result, prior, u] at eq ⊢
      rw [exhausted, scan, reward, spent]
      by_cases a : t 0 ∈ m
      · by_cases b : t 0 ∈ s
        · cases n <;> simp [a, b, pay, issued]
        · simpa [a, b, Nat.add_comm 1] using eq k
      · simpa [a, Nat.add_comm 1] using eq (k+1)

private theorem last {x y : X} (skip : x ∉ m) (hit : y ∈ m) (ok : y ∈ s)
    (n : Nat) (pos : 0 < n) :
    ∃ t : Fin n → X, spent m s n 14 t = n ∧ result m s n 14 t = .issue := by
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => exact ⟨fun _ => y, by simp [spent, hit, ok, result, exhausted, scan]⟩
    | succ n ih =>
      obtain ⟨u, h, r⟩ := ih (Nat.zero_lt_succ _)
      refine ⟨Fin.cons x u, ?_, ?_⟩
      · rw [spent]
        simp only [Fin.cons_zero, skip, if_false, Fin.cons_succ, h, Nat.add_comm 1]
      · unfold result
        rw [exhausted, scan]
        simpa only [result, Fin.cons_zero, skip, if_false, Fin.cons_succ] using r

variable {i c : Nat}

def model (hc : c < newCT i) :
    ScanLaw (result (offered i c) (selected i c) (strict.O i) 14)
      (prior (offered i c) (selected i c) (strict.O i) 14)
      (spent (offered i c) (selected i c) (strict.O i) 14) i Unit Unit where
  request _ := ⟨c,hc⟩
  draw _ t _ := t
  uniform _ := by simp
  cost _ _ _ _ := le_rfl
  law _ := by
    refine ⟨pay, ⟨?_, ?_⟩, fun t => (Fintype.expect_const _).trans (law _ _ _ _ t)⟩
    · intros
      unfold pay
      split
      · exact zero_le_one
      · exact zero_le_one.trans (blockRate_one _)
    · intro a b le
      refine expect_le_expect fun x _ => ?_
      split
      · unfold pay
        have := le.1
        split_ifs <;> first | exact le_rfl | exact blockRate_one _ | omega
      · exact le_rfl

private theorem final_price (hi : i < 4) : 0 < strict.O i ∧ multiplier i < R ^ strict.O i := by
  have checks : ∀ j < 4, 0 < strict.O j ∧ strict.SR j < 2 * 10^10 ∧
      BUDGET_SIGN ≤ 16 * strict.O j := by decide +kernel
  obtain ⟨pos, small, big⟩ := checks i hi
  refine ⟨pos, lt_of_lt_of_le (b := (2:ℝ)) ?_ ?_⟩
  · rw [multiplier, div_lt_iff₀ (by norm_num)]
    exact_mod_cast small
  · rw [blockRate, ← Real.rpow_mul_natCast (by norm_num)]
    conv => lhs; rw [← Real.rpow_one 2]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    rw [div_mul_eq_mul_div, le_div_iff₀ (by norm_num [BUDGET_SIGN]), one_mul]
    exact_mod_cast big

/-- Positive probability of accepting on the last draw disproves the
old conditional test at prior cost zero. -/
theorem separation (hi : i < 4) (hc : c < newCT i) :
    let d := result (offered i c) (selected i c) (strict.O i) 14
    let p := prior (offered i c) (selected i c) (strict.O i) 14
    let o := spent (offered i c) (selected i c) (strict.O i) 14
    Factor d p o (multiplier i) ∧ ¬ OnIssued d p o (multiplier i) := by
  intro d p o
  refine ⟨(model hc).factor hi, fun old => ?_⟩
  obtain ⟨pos, gt⟩ := final_price hi
  let x := BitVec.ofNat 256 (Draw.cutoff i)
  have miss : x ∉ offered i c := by
    have cut := Draw.cutoff_rejected hi
    have read : Draw.read x = BitVec.ofNat 144 (Draw.cutoff i) := by
      rw [← BitVec.toNat_inj, Draw.read_toNat,
        show x.toNat = Draw.cutoff i from Nat.mod_eq_of_lt (cut.1.trans (by decide)),
        BitVec.toNat_ofNat]
    simp [offered, Draw.accept, read, cut.2]
  have someHit : (selected i c).Nonempty := by
    have h : 0 < Uniform2752.Offers.mass (selected i c) := by
      rw [selected_mass hi hc, Uniform2752.Bridge.chance]
      have := (gates_strict i hi).1
      unfold Alt131.KH Alt131.A
      positivity
    by_contra no
    simp [Uniform2752.Offers.mass, not_nonempty_iff_eq_empty.mp no] at h
  obtain ⟨y, ok⟩ := someHit
  obtain ⟨t, full, accept⟩ := last _ _ miss (selected_sub i c ok) ok _ pos
  have bound := old 0
  rw [expect_mul] at bound
  apply bound.not_gt
  refine expect_lt_expect (fun u _ => ?_) ⟨t, mem_univ t, ?_⟩
  · by_cases h : o u = strict.O i
    · have zero : p u = 0 := if_pos h
      rw [if_pos zero, if_pos zero, h]
      exact mul_le_mul_of_nonneg_left gt.le (by cases d u <;> simp [issued])
    · have nz : p u ≠ 0 := by unfold p prior; simp [show spent _ _ _ _ u ≠ _ from h]
      simp [nz]
  · have zero : p t = 0 := if_pos full
    change o t = strict.O i at full
    change d t = .issue at accept
    simpa [zero, accept, full, issued] using gt

#print axioms model
#print axioms separation
end
end Alias29.SignRetry.PaidLoop.Allowance.Delay
