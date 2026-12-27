import Uniform2752WalkGuardSeedStep
import Uniform2752WalkGuardAge

/-! Statement and proofs; built by the lead before landing.

WalkGuard, §2.1 of the note Uniform2754WorkerThreeWalkGuard (the seed), one first coordinate `k ≤ q`.
With `S k = ∑_{i ≤ q-k} ∑_{F ≤ 1} vv u q (k+i) k F` and `dd = u^q 2^500`, the live mass of the root at
`k` plus its old entry is at most `S k / dd + 2 (q-k+1) + 1` (`per_k`): each eligible entry is at most
`aa/dd + 1` (`entry_a`), the old entry is the ceiling of the rejected terms (`erased_mul`, `old_le`),
`aa + bb = vv`, and floors of sums dominate sums of floors. -/
namespace WarmCore.Intake.Light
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

#print axioms two_level
#print axioms entry_a
#print axioms erased_mul
#print axioms per_k
end WarmCore.Intake.Light
