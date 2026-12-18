import RootGuardCertOwner
import RootIndividual
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.CertifiedGuard
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootBudget RootIndividual
open _root_.Short2755.Primary.Grid.Join.Measure Terminal
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable (i : Fin 31) (b : Fin (load i) → Front)

def m (j : Fin 512) := preMass i b j * Cert.exactMean (Terminal.count i b j)
def s (j : Fin 512) := (preMass i b j)^2 * Cert.secondBound (Terminal.count i b j)
def t (j : Fin 512) := tilt (m i b j) (s i b j)
def light (j : Fin 512) := t i b j * m i b j
def mass := ∑ j, m i b j
def bill :=
  let r := ∑ j, light i b j
  let v := (∑ j, (t i b j)^2 * s i b j) + r^2 - ∑ j, (light i b j)^2
  mass i b - r + best r v

theorem grow {x v w : ℚ} (hx : 0 ≤ x) (hv : 0 ≤ v) (h : v ≤ w) :
    best x v ≤ best x w := by
  have hd := (repricing .equal).1
  apply (minimizes hx hv (admissible x w hx)).trans
  unfold best RootIndividual.charge
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))

theorem localBound :
    RootBudget.cost univ (fundsAt (split i) b) ≤ bill i b := by
  let F := fundsAt (split i) b
  have nn (j : Fin 512) (a : (split i).A) : 0 ≤ F j a := groupNN _ _ _
  have eq (j : Fin 512) : mu F j = m i b j := Cert.ownerFirst i b j
  have pm (j : Fin 512) : 0 ≤ m i b j := (umean_nonneg (nn j)).trans (eq j).le
  have ps (j : Fin 512) : 0 ≤ s i b j :=
    (umean_nonneg (fun a => sq_nonneg (F j a))).trans (Cert.ownerSecond i b j)
  have ht {x y : ℚ} (hx : 0 ≤ x) (hy : 0 ≤ y) : 0 ≤ tilt x y := by
    have hd := (repricing .equal).1
    unfold tilt
    split <;> positivity
  have pt (j : Fin 512) : 0 ≤ t i b j := ht (pm j) (ps j)
  let g := fun j a => t i b j * F j a
  have ng (j : Fin 512) (a : (split i).A) : 0 ≤ g j a := mul_nonneg (pt j) (nn j a)
  have joint : ∀ j k, j ≠ k → umean (split i).A (fun a => g j a * g k a) ≤ mu g j * mu g k :=
    fun j k h => (Terminal.joint i b j k h (fun x => t i b j * x) (fun x => t i b k * x)).le
  apply (pooled univ F g ng
    (fun j a => mul_le_of_le_one_left (nn j a) (admissible _ _ (pm j))) joint).trans
  have mg (j : Fin 512) : mu g j = light i b j := by
    unfold mu light
    simp only [g,umean_mul_left]
    exact congrArg (t i b j * ·) (eq j)
  have sg (j : Fin 512) : umean (split i).A (fun a => (g j a)^2) ≤ (t i b j)^2 * s i b j := by
    simp only [g,mul_pow,umean_mul_left]
    exact mul_le_mul_of_nonneg_left (Cert.ownerSecond i b j) (sq_nonneg _)
  have hn : 0 ≤ RootIndividual.second univ g :=
    (umean_nonneg fun a => sq_nonneg (∑ j, g j a)).trans (second_le univ g joint)
  have hn' : 0 ≤ RootIndividual.first univ g :=
    sum_nonneg fun j _ => umean_nonneg (ng j)
  have h := grow hn' hn (show RootIndividual.second univ g ≤
       (∑ j, (t i b j)^2 * s i b j) + (RootIndividual.first univ g)^2 - ∑ j, (mu g j)^2 from
     sub_le_sub (add_le_add (sum_le_sum fun j _ => sg j) le_rfl) le_rfl)
  unfold RootIndividual.adjusted bill mass
  apply le_trans (add_le_add le_rfl h)
  simp only [RootIndividual.first,mg,eq,le_refl]

theorem row :
    umean (Hist i) (fun H => price (obs i H)) ≤ umean (Fin (load i) → Front) (bill i) := by
  rw [←umean_equiv (split i).unpack.symm,umean_prod]
  apply umean_mono
  intro v
  simpa only [RootBudget.cost,fundsAt,partition] using localBound i v
#print axioms row
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.CertifiedGuard
