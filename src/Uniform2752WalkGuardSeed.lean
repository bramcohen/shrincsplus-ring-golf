import Uniform2752WalkGuardSeedStep
import Uniform2752WalkGuardAge
import Uniform2754ChainWarmProofTraceLight
import Uniform2752WalkGuardMass
import Uniform2752WalkGuardSums
namespace WarmCore.Intake.Light
section
open Token
set_option exponentiation.threshold 65536

theorem acc_split (g : Nat → Nat) (k : Nat) (h : ∀ l, l < k → g l = 0) (m : Nat) :
    accumulate g (k+m) = accumulate (fun i => g (k+i)) m := by
  induction m with
  | zero => exact acc_zero g k h
  | succ m ih => rw [← Nat.add_assoc, accumulate, ih, accumulate]

theorem two_level (f : Nat → Nat → Nat) (d : Nat) (hd : 0 < d) (n : Nat) :
    accumulate (fun i => accumulate (fun F => f i F / d + 1) 2) n ≤
      accumulate (fun i => accumulate (fun F => f i F) 2) n / d + n*2 := by
  have h1 : ∀ i, accumulate (fun F => f i F / d + 1) 2 ≤
      accumulate (fun F => f i F) 2 / d + 2 := by
    intro i
    have a := acc_add (fun F => f i F / d) (fun _ => 1) 2
    have b := acc_const 1 2
    have c := acc_div_le (fun F => f i F) d hd 2
    omega
  have h2 := accumulate_le n (fun i _ => h1 i)
  have a := acc_add (fun i => accumulate (fun F => f i F) 2 / d) (fun _ => 2) n
  have b := acc_const 2 n
  have c := acc_div_le (fun i => accumulate (fun F => f i F) 2) d hd n
  omega

/-- Terms kept in the live mass (`aa`) and terms rejected into the old entry (`bb`). -/
def aa (u q early late k i F : Nat) : Nat :=
  if i < F ∨ root u q early late k i 0 0 F 0 0 = 0 then 0 else vv u q (k+i) k F

def bb (u q early late k i F : Nat) : Nat :=
  if i < F ∨ root u q early late k i 0 0 F 0 0 = 0 then vv u q (k+i) k F else 0

theorem aa_add_bb (u q early late k i F : Nat) :
    aa u q early late k i F + bb u q early late k i F = vv u q (k+i) k F := by
  by_cases r : i < F ∨ root u q early late k i 0 0 F 0 0 = 0
  · simp [aa, bb, r]
  · simp [aa, bb, r]

theorem entry_a (u q early late k i F : Nat) (hu : 1 ≤ u) :
    eligible (root u q early late) k i 0 0 F 0 0 ≤ aa u q early late k i F / dd u q + 1 := by
  have h := entry_le u q early late k i F hu
  unfold aa
  by_cases r : i < F ∨ root u q early late k i 0 0 F 0 0 = 0
  · rw [if_pos r] at h ⊢
    rw [Nat.zero_div]
    omega
  · rw [if_neg r] at h ⊢
    exact h

theorem live_le (u q early late k : Nat) (hu : 1 ≤ u) :
    gross (eligible (root u q early late)) q k ≤
      accumulate (fun i => accumulate (fun F => aa u q early late k i F) 2) (q-k+1) / dd u q
        + (q-k+1)*2 := by
  rw [gross_root]
  refine Nat.le_trans (accumulate_le _ fun i _ => accumulate_le _ fun F _ =>
    entry_a u q early late k i F hu) ?_
  exact two_level (fun i F => aa u q early late k i F) (dd u q) (dd_pos u q hu) (q-k+1)

theorem erased_mul (u q early late k : Nat) (hk : k ≤ q) :
    erased q u (root u q early late) k * 2^192 =
      accumulate (fun i => accumulate (fun F => bb u q early late k i F) 2) (q-k+1) := by
  have key : ∀ l, l < k → accumulate (fun F =>
      if k ≤ l ∧ (l-k < F ∨ root u q early late k (l-k) 0 0 F 0 0 = 0) then
        comb q l * (u-1)^(q-l) * digit l k F
      else 0) 2 = 0 := by
    intro l hl
    apply acc_zero
    intro F _
    have h : ¬ k ≤ l := by omega
    simp [h]
  unfold erased
  rw [show q + 1 = k + (q-k+1) by omega]
  rw [acc_split _ k key]
  rw [← accumulate_mul]
  apply acc_congr
  intro i _
  try dsimp only
  rw [← accumulate_mul]
  apply acc_congr
  intro F _
  try dsimp only
  unfold bb vv wt
  have e : k + i - k = i := by omega
  by_cases r : i < F ∨ root u q early late k i 0 0 F 0 0 = 0
  · simp [e, r]
  · simp [e, r]

theorem old_le (u q early late k : Nat) (hu : 1 ≤ u) (hk : k ≤ q) :
    up (erased q u (root u q early late) k) (dd u q) (2^192) ≤
      accumulate (fun i => accumulate (fun F => bb u q early late k i F) 2) (q-k+1) / dd u q + 1 := by
  unfold up
  rw [erased_mul u q early late k hk]
  exact ceil_le _ _ (dd_pos u q hu)

theorem per_k (u q early late k : Nat) (hu : 1 ≤ u) (hk : k ≤ q) :
    gross (eligible (root u q early late)) q k +
        up (erased q u (root u q early late) k) (dd u q) (2^192) ≤
      accumulate (fun i => accumulate (fun F => vv u q (k+i) k F) 2) (q-k+1) / dd u q
        + (q-k+1)*2 + 1 := by
  have a := live_le u q early late k hu
  have b := old_le u q early late k hu hk
  have c : accumulate (fun i => accumulate (fun F => aa u q early late k i F) 2) (q-k+1) +
      accumulate (fun i => accumulate (fun F => bb u q early late k i F) 2) (q-k+1) =
      accumulate (fun i => accumulate (fun F => vv u q (k+i) k F) 2) (q-k+1) := by
    rw [← acc_add]
    apply acc_congr
    intro i _
    try dsimp only
    rw [← acc_add]
    apply acc_congr
    intro F _
    try dsimp only
    exact aa_add_bb u q early late k i F
  have d := add_div_le
    (accumulate (fun i => accumulate (fun F => aa u q early late k i F) 2) (q-k+1))
    (accumulate (fun i => accumulate (fun F => bb u q early late k i F) 2) (q-k+1))
    (dd u q) (dd_pos u q hu)
  rw [c] at d
  omega
end
section
open Token
set_option exponentiation.threshold 65536
set_option maxRecDepth 32000

/-- The seed mass at load `l`: both flag indices, all first coordinates `k ≤ l`. -/
def seedSum (l : Nat) : Nat := accumulate (fun k => accumulate (fun F => digit l k F) 2) (l+1)

/-- Inequality (1) at load `l`. -/
abbrev SeedAt (l : Nat) : Prop := 16 * seedSum l ≤ 15 * 2^500

theorem seedAll : (List.range 29).all (fun l => decide (SeedAt l)) = true := by
  decide +kernel

theorem seedCheck : ∀ l, l ≤ 28 → SeedAt l := by
  intro l hl
  have h := List.all_eq_true.mp seedAll l (List.mem_range.mpr (by omega))
  exact of_decide_eq_true h
end
section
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
end
end WarmCore.Intake.Light
