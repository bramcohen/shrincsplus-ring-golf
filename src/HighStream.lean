import RootCountModel
namespace Short2755.Primary.RootGame.HighTail
open Windows Distinct CountCert Finset FitsCert RateAudit ShrincsGolfCandidate.CodeW
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {J : Type} [Fintype J] [DecidableEq J] (ρ : Law J) (j : J)

def hits (g : List Choice → ℚ) : ℕ → List Choice → ℚ
  | 0,H => g H
  | n+1,H => umean Choice (fun x => hits g n (x::H))

def bucket (g : List Choice → ℚ) : ℕ → List Choice → ℚ
  | 0,H => g H
  | n+1,H => ρ.ev fun k => umean Choice fun x => bucket g n (if k = j then x::H else H)

theorem interchange (p : ℚ) (g : List Choice → ℚ) (n i : ℕ) (H : List Choice) :
    umean Choice (fun x => single p (fun m => hits g m (x::H)) n i) =
      single p (fun m => hits g m H) n (i+1) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [single,umean_add,umean_mul_left,ih]

theorem project (g : List Choice → ℚ) (n : ℕ) (H : List Choice) :
    bucket ρ j g n H = single (ρ.wt j) (fun m => hits g m H) n 0 := by
  induction n generalizing H with
  | zero => rfl
  | succ n ih =>
    rw [bucket,single]
    let a := single (ρ.wt j) (fun m => hits g m H) n 0
    let b := single (ρ.wt j) (fun m => hits g m H) n (0+1)
    have e : (fun k => umean Choice (fun x => bucket ρ j g n (if k = j then x::H else H))) =
        (fun k => a + if k = j then b-a else 0) := by
      funext k
      by_cases h : k = j
      · simp only [h,ite_true,ih,interchange]
        unfold a b
        ring
      · simp only [if_neg h,umean_const,ih,add_zero,a]
    rw [e,RootGame.add,RootGame.const,Distinct.atom]
    unfold a b
    ring

theorem bucketNN (g : List Choice → ℚ) (nn : ∀ H, 0 ≤ g H) (n : ℕ) (H : List Choice) :
    0 ≤ bucket ρ j g n H := by
  induction n generalizing H with
  | zero => exact nn _
  | succ n ih =>
    rw [bucket,Law.ev]
    exact sum_nonneg fun k _ => mul_nonneg (ρ.pos _) (umean_nonneg fun _ => ih _)
#print axioms project
end
end Short2755.Primary.RootGame.HighTail
