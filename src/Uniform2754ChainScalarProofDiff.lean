import Uniform2754ChainScalarProofGuard
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
open _root_.Alias29
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
noncomputable section

theorem deltaSum {α : Type} (s : Finset α) (f : α → ℕ → ℚ) (d : ℕ) :
    delta8 (fun i => ∑ a ∈ s, f a i) d = ∑ a ∈ s, delta8 (f a) d := by
  induction d generalizing f with
  | zero => simp [delta8]
  | succ d ih =>
    rw [delta8]
    simp_rw [←sum_sub_distrib]
    exact ih (fun a i => f a (i+1)-f a i)

theorem deltaMul (c : ℚ) (f : ℕ → ℚ) (d : ℕ) :
    delta8 (fun i => c*f i) d = c*delta8 f d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [delta8,delta8]
    simp_rw [←mul_sub]
    exact ih _

theorem deltaTwice (f : ℕ → ℚ) (m n : ℕ) :
    delta8 (fun d => delta8 (fun i => f (d+i)) n) m = delta8 f (m+n) := by
  induction n generalizing f with
  | zero => simp [delta8]
  | succ n ih =>
    rw [←Nat.add_assoc,delta8]
    simpa only [delta8, Nat.add_assoc] using ih (fun d => f (d+1)-f d)

theorem terminalDiff (d i l : ℕ) :
    delta8 (fun z => terminal z i l) d = terminalPrice8 d i l := by
  unfold terminal terminalPrice8
  simp_rw [deltaSum, deltaMul]
  have e (a b : ℕ) :
      delta8 (fun z => if a+b ≤ 4 then merged a b * (polyPrice (l-b) z:ℚ) else 0) d =
      grade8 d (l-b,a,b) := by
    unfold grade8
    by_cases h : a+b ≤ 4
    · simp only [h, if_true, deltaMul]; rw [mul_comm]
    have z : delta8 (fun _ => 0) d = 0 := by
      induction d with
      | zero => rfl
      | succ d ih => simpa [delta8] using ih
    simp [h,z]
  simp_rw [deltaSum, deltaMul, e, mul_sum, ←mul_assoc]
  let f := fun a => ∑ b ∈ range (l+1), (i.choose a:ℚ) * l.choose b * grade8 d (l-b,a,b)
  change (∑ a ∈ range 5, f a) = ∑ a ∈ range (i+1), f a
  by_cases h : 5 ≤ i+1
  · apply sum_subset (range_mono h)
    intro a _ ha
    simp only [mem_range] at ha
    apply sum_eq_zero
    intro b _
    simp [grade8, show ¬ a+b ≤ 4 by omega]
  symm
  apply sum_subset (range_mono (by omega))
  intro a _ ha
  simp only [mem_range] at ha
  simp [f,Nat.choose_eq_zero_of_lt (show i < a by omega)]
#print axioms terminalDiff
end
end Uniform2754.ChainScalarProof
