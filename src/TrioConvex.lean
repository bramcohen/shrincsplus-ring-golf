import TrioDiagonal
namespace Short2755.Primary.Trio
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000

def cost (m s z : ℚ) := best (z*m) (z^2*s)
def chosen (m s z : ℚ) := tilt (z*m) (z^2*s) * z
def test (m s z q : ℚ) := (z-q)*m + q^2/(4*d .equal)*s

theorem achieved (m s z : ℚ) : cost m s z = test m s z (chosen m s z) := by
  unfold cost best RootIndividual.charge test chosen
  ring
theorem feasible {m s z : ℚ} (hm : 0 ≤ m) (hs : 0 ≤ s) (hz : 0 ≤ z) :
    0 ≤ chosen m s z ∧ chosen m s z ≤ z :=
  ⟨mul_nonneg (posTilt (mul_nonneg hz hm) (mul_nonneg (sq_nonneg z) hs)) hz,
   mul_le_of_le_one_left hz (admissible _ _ (mul_nonneg hz hm))⟩

theorem choice {m s z q : ℚ} (hm : 0 ≤ m) (hs : 0 ≤ s) (hz : 0 ≤ z)
    (h : q ≤ z) : cost m s z ≤ test m s z q := by
  have hd := (repricing .equal).1
  rcases hz.eq_or_lt with e|hp
  · subst z
    rw [achieved]
    simp only [chosen,mul_zero,test,sub_zero,zero_mul,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,zero_div,add_zero]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr h) hm) (by positivity)
  apply (minimizes (mul_nonneg hz hm) (mul_nonneg (sq_nonneg z) hs)
    ((div_le_one hp).mpr h)).trans
  unfold RootIndividual.charge test
  exact le_of_eq (by field_simp)

theorem mix {m s x y a b : ℚ} (hm : 0 ≤ m) (hs : 0 ≤ s) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (e : a+b=1) :
    cost m s (a*x+b*y) ≤ a*cost m s x + b*cost m s y := by
  let u := chosen m s x
  let v := chosen m s y
  have h : a*u+b*v ≤ a*x+b*y :=
    add_le_add (mul_le_mul_of_nonneg_left (feasible hm hs hx).2 ha)
      (mul_le_mul_of_nonneg_left (feasible hm hs hy).2 hb)
  apply (choice hm hs (by positivity) h).trans
  rw [achieved m s x,achieved m s y]
  have hd := (repricing .equal).1
  have eq : (a*u+b*v)^2 ≤ a*u^2+b*v^2 := by
    have t : b=1-a := by linarith
    apply sub_nonneg.mp
    exact (mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u-v))).trans_eq (by rw [t]; ring)
  have r := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right eq
    (show 0 ≤ 4*d .equal by positivity)) hs
  unfold test
  change _ ≤ a*((x-u)*m+u^2/(4*d .equal)*s)+b*((y-v)*m+v^2/(4*d .equal)*s)
  apply (add_le_add le_rfl r).trans
  exact le_of_eq (by ring)

theorem scaled {m s z : ℚ} (hm : 0 ≤ m) (hs : 0 ≤ s) (hz : 0 ≤ z) :
    cost m s z = z * best m (z*s) := by
  have e (t : ℚ) : RootIndividual.charge (z*m) (z^2*s) t = z * RootIndividual.charge m (z*s) t := by unfold RootIndividual.charge; ring
  apply le_antisymm
  · apply (minimizes (mul_nonneg hz hm) (mul_nonneg (sq_nonneg z) hs) (admissible _ (z*s) hm)).trans
    exact (e _).le
  · unfold cost
    rw [show best (z*m) (z^2*s) = _ from (e (tilt (z*m) (z^2*s)))]
    exact mul_le_mul_of_nonneg_left (minimizes hm (mul_nonneg hz hs)
      (admissible _ _ (mul_nonneg hz hm))) hz
theorem unitMono {m s x y : ℚ} (hm : 0 ≤ m) (hs : 0 ≤ s) (hx : 0 ≤ x) (h : x ≤ y) :
    best m (x*s) ≤ best m (y*s) := by
  apply (minimizes hm (mul_nonneg hx hs) (admissible _ (y*s) hm)).trans
  have hd := (repricing .equal).1
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h hs) (by positivity))
#print axioms mix
#print axioms scaled
end
end Short2755.Primary.Trio
