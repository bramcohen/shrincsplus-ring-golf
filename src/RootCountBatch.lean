import RootCountAppend
namespace Short2755.Primary.RootGame.CountCert
open FitsCert Distinct ShrincsGolfCandidate.CodeW RateAudit Finset
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6500
variable {J : Type} [Fintype J] [DecidableEq J]

-- Each step performs one fresh request. Only a successful request continues.
def batch (step : (J → Choice → ℚ) → ℚ) (g : Sample J → ℚ) :
    ℕ → (c : J → ℕ) → Body c → ℚ
  | 0,c,H => g (record c H)
  | n+1,c,H => step (fun j x => batch step g n (tick c j) (insertAt c j H x))

omit [DecidableEq J] in
theorem commute {A : Type} [Fintype A] (ρ : Law J) (f : J → A → ℚ) :
    umean A (fun a => ρ.ev (fun j => f j a)) = ρ.ev (fun j => umean A (f j)) := by
  unfold Law.ev
  rw [umean_sum univ (fun j a => ρ.wt j * f j a)]
  simp_rw [umean_mul_left]

theorem batchMean (step : (J → Choice → ℚ) → ℚ) (ρ : Law J) (u : ℚ)
    (h : ∀ f, step f = u * ρ.ev (fun j => umean Choice (f j)))
    (g : Sample J → ℚ) (n : ℕ) (c : J → ℕ) :
    umean (Body c) (batch step g n c) =
    u^n * roll ρ (fun t => umean (Body t) (fun H => g (record t H))) n c := by
  induction n generalizing c with
  | zero => simp only [pow_zero, one_mul, roll, batch]
  | succ n ih =>
    rw [roll,pow_succ',mul_assoc]
    have b : batch step g (n+1) c = fun H => u * ρ.ev (fun j =>
        umean Choice (fun x => batch step g n (tick c j) (insertAt c j H x))) := by
      funext H
      rw [batch,h]
    rw [b,umean_mul_left,commute ρ (fun j H =>
      umean Choice (fun x => batch step g n (tick c j) (insertAt c j H x)))]
    simp_rw [inserted,ih]
    rw [RootGame.mul]

theorem batchStart (step : (J → Choice → ℚ) → ℚ) (ρ : Law J) (u : ℚ)
    (h : ∀ f, step f = u * ρ.ev (fun j => umean Choice (f j)))
    (g : Sample J → ℚ) (n : ℕ) :
    batch step g n (fun _ => 0) default =
    u^n * roll ρ (fun t => umean (Body t) (fun H => g (record t H))) n (fun _ => 0) := by
  have b := batchMean step ρ u h g n (fun _ => 0)
  let f := batch step g n (fun _ => 0)
  have eq : f = fun _ => f default := by
    funext H
    apply congrArg f
    funext j i
    exact Fin.elim0 i
  change umean _ f = _ at b
  rw [eq,umean_const] at b
  exact b
#print axioms batchStart
end
end Short2755.Primary.RootGame.CountCert
