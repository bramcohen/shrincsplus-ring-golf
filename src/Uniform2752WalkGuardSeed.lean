import Uniform2752WalkGuardSeedK
import Uniform2752WalkGuardSeedCheck
import Uniform2752WalkGuardMass
import Uniform2752WalkGuardSums

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §2.1 of the note Uniform2754WorkerThreeWalkGuard: the seed bound
`16 M_0 ≤ 15 D + 16·2^80` with `D = 2^192`, the hypothesis `seed` of `mass_induction`.
Summing `per_k` over `k ≤ q` gives `M_0 ≤ (∑_k S k) / dd + 59 (q+1)` (`acc_div_le`). The double sum
`∑_k ∑_{i ≤ q-k}` is flipped to `∑_{l ≤ q} ∑_{k ≤ l}` (`acc_flip`), which turns `∑_k S k` into
`∑_l wt l · seedSum l · 2^192` (`flip_seed`). Inequality (1) (`seedCheck`) and the binomial total
`∑_l wt l = u^q` (`binom_total`) give `16 ∑_k S k ≤ 15 · 2^192 · dd`, and `seed_div` divides by `dd`. -/
namespace WarmCore.Intake.Light
open Finset Token
set_option exponentiation.threshold 65536

theorem acc_mul_left (c : Nat) (f : Nat → Nat) (n : Nat) :
    accumulate (fun x => c * f x) n = c * accumulate f n := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate, accumulate, ih, Nat.mul_add]

theorem acc_flip (g : Nat → Nat → Nat) (q : Nat) :
    accumulate (fun k => accumulate (fun i => g k (k+i)) (q-k+1)) (q+1) =
      accumulate (fun l => accumulate (fun k => g k l) (l+1)) (q+1) := by
  simp only [acc_eq]
  calc ∑ k ∈ range (q+1), ∑ i ∈ range (q-k+1), g k (k+i)
      = ∑ k ∈ range (q+1), ∑ l ∈ Ico k (q+1), g k l := by
        apply Finset.sum_congr rfl
        intro k hk
        have h := Finset.mem_range.mp hk
        rw [Finset.sum_Ico_eq_sum_range, show q+1-k = q-k+1 by omega]
    _ = ∑ l ∈ range (q+1), ∑ k ∈ range (l+1), g k l :=
        Finset.sum_comm' (fun k l => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)

/-- The seed sum at first coordinate `k`. -/
def Sk (u q k : Nat) : Nat :=
  accumulate (fun i => accumulate (fun F => vv u q (k+i) k F) 2) (q-k+1)

theorem flip_seed (u q : Nat) :
    accumulate (fun k => Sk u q k) (q+1) =
      accumulate (fun l => wt u q l * seedSum l * 2^192) (q+1) := by
  refine Eq.trans (acc_flip (fun k l => accumulate (fun F => vv u q l k F) 2) q) ?_
  apply acc_congr
  intro l _
  have e : ∀ k, accumulate (fun F => vv u q l k F) 2 =
      wt u q l * accumulate (fun F => digit l k F) 2 * 2^192 := by
    intro k
    unfold vv
    rw [accumulate_mul, acc_mul_left]
  rw [acc_congr (l+1) (fun k _ => e k), accumulate_mul, acc_mul_left]
  rfl

theorem seed_sum_bound (u q : Nat) (hu : 1 ≤ u) (hq : q ≤ 28) :
    16 * accumulate (fun k => Sk u q k) (q+1) ≤ 15 * 2^192 * dd u q := by
  rw [flip_seed]
  have hb : accumulate (fun l => wt u q l) (q+1) = u^q := by
    rw [acc_eq]
    exact binom_total q u hu
  have h1 : 16 * accumulate (fun l => wt u q l * seedSum l * 2^192) (q+1) =
      accumulate (fun l => 16 * (wt u q l * seedSum l * 2^192)) (q+1) :=
    (acc_mul_left 16 _ _).symm
  have h2 : accumulate (fun l => 16 * (wt u q l * seedSum l * 2^192)) (q+1) ≤
      accumulate (fun l => wt u q l * (15 * 2^500 * 2^192)) (q+1) := by
    apply accumulate_le
    intro l hl
    have h := seedCheck l (by omega)
    unfold SeedAt at h
    calc 16 * (wt u q l * seedSum l * 2^192)
        = wt u q l * (16 * seedSum l) * 2^192 := by ring
      _ ≤ wt u q l * (15 * 2^500) * 2^192 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
      _ = wt u q l * (15 * 2^500 * 2^192) := by ring
  have h3 : accumulate (fun l => wt u q l * (15 * 2^500 * 2^192)) (q+1) =
      u^q * (15 * 2^500 * 2^192) := by
    rw [accumulate_mul, hb]
  calc 16 * accumulate (fun l => wt u q l * seedSum l * 2^192) (q+1)
      ≤ u^q * (15 * 2^500 * 2^192) := by omega
    _ = 15 * 2^192 * dd u q := by unfold dd; ring

theorem seed_bound (s : Setup) (hu : 1 ≤ s.u) (hq : s.q ≤ 28) :
    16 * mass s 0 ≤ 15 * 2^192 + 16 * 2^80 := by
  have h1 : mass s 0 ≤ accumulate
      (fun k => Sk s.u s.q k / dd s.u s.q + (s.q-k+1)*2 + 1) (s.q+1) :=
    accumulate_le (s.q+1) (fun k hk => per_k s.u s.q s.early s.late k hu (by omega))
  have h2 : accumulate (fun k => Sk s.u s.q k / dd s.u s.q + (s.q-k+1)*2 + 1) (s.q+1) ≤
      accumulate (fun k => Sk s.u s.q k / dd s.u s.q + 59) (s.q+1) :=
    accumulate_le (s.q+1) (fun k hk => by omega)
  have a := acc_add (fun k => Sk s.u s.q k / dd s.u s.q) (fun _ => 59) (s.q+1)
  have b := acc_const 59 (s.q+1)
  have c := acc_div_le (fun k => Sk s.u s.q k) (dd s.u s.q) (dd_pos s.u s.q hu) (s.q+1)
  have d := seed_div (accumulate (fun k => Sk s.u s.q k) (s.q+1)) (dd s.u s.q) (2^192)
    (dd_pos s.u s.q hu) (seed_sum_bound s.u s.q hu hq)
  have h80 : 1711 ≤ 2^80 := by decide
  omega

#print axioms acc_flip
#print axioms flip_seed
#print axioms seed_sum_bound
#print axioms seed_bound
end WarmCore.Intake.Light
