import Uniform2754HighSourceDot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
open Finset
noncomputable section
set_option maxHeartbeats 2500000
abbrev Stream := ℕ → ℕ → Finset Entry
abbrev Grid := ℕ → ℕ → ℕ → ℕ → ℚ
structure Grant where
  idle : ℚ
  B : ℚ
  C : ℚ
  D : ℚ

def Grant.ok (x : Grant) := 0≤x.idle ∧ 0≤x.B ∧ 0≤x.C ∧ 0≤x.D
def packed (s : Stream) : Grid := fun h d => grid (s h d)
def term (P : Grid) (x : Grant) (h y i j l : ℕ) :=
  (x.idle * P h y i j + x.B * P (h+1) y (i+1) j + x.C * P (h+1) y i (j+1) +
    x.D * P h (y+1) i j * (y+1:ℕ)) * y.descFactorial l

def raw (s : Stream) (h y i j l : ℕ) :=
  ∑ a ∈ s h y, a.w * falling a.b a.c y i j l

theorem packedOrdinary (s : Stream) (h y i j l : ℕ) :
    packed s h y i j * y.descFactorial l = raw s h y i j l := by
  unfold packed grid raw factor falling
  rw [sum_mul]
  apply sum_congr rfl
  intro a _
  push_cast
  ring

theorem exactTerm (s : Stream) (x : Grant) (h y i j l : ℕ) :
    term (packed s) x h y i j l =
      x.idle * raw s h y i j l + x.B * raw s (h+1) y (i+1) j l +
      x.C * raw s (h+1) y i (j+1) l + x.D * raw s h (y+1) i j (l+1) := by
  simp only [←packedOrdinary,term,Nat.succ_descFactorial_succ]
  push_cast
  ring

def value (P : Grid) (x : Grant) (lag r f d : ℕ) :=
  ∑ z ∈ terms.toFinset, (triplePoly lag r (single z) : ℚ) *
    term P x (f+z.1+z.2.1) (d+z.2.2) z.1 z.2.1 z.2.2

theorem valueMono {P G : Grid} (x : Grant) (valid : x.ok) (lag r f d : ℕ)
    (le : ∀ h y i j, i+j ≤ 4 → P h y i j ≤ G h y i j) :
    value P x lag r f d ≤ value G x lag r f d := by
  unfold value
  apply sum_le_sum
  intro z m
  have u : z.1+z.2.1 ≤ 3 := by
    exact (by decide : ∀ a ∈ terms, a.1+a.2.1 ≤ 3) z (List.mem_toFinset.mp m)
  obtain ⟨a,b,c,e⟩ := valid
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold term
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (le _ _ _ _ (by omega)) a)
    (mul_le_mul_of_nonneg_left (le _ _ _ _ (by omega)) b))
    (mul_le_mul_of_nonneg_left (le _ _ _ _ (by omega)) c))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le _ _ _ _ (by omega)) e)
      (by positivity))
#print axioms exactTerm
#print axioms valueMono
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
