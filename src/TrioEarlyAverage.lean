import TrioEarlySquare
namespace Short2755.Primary.TrioCross
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
structure Stats where
  m : ℚ
  t : ℚ
def stats (r : Rates) (n f s : ℚ) : Stats :=
    ⟨s+firstMoment r n f,s^2+2*s*firstMoment r n f+secondMoment r n f⟩
variable {X : Type} [Fintype X] [Nonempty X]
def within (f : X → ℚ) (v : Stats) :=
    (∀ x, 0 ≤ f x) ∧ umean X f ≤ v.m ∧ umean X (fun x => f x^2) ≤ v.t
theorem within.nn {f : X → ℚ} {v : Stats} (h : within f v) : 0 ≤ v.m ∧ 0 ≤ v.t :=
    ⟨(umean_nonneg h.1).trans h.2.1,(umean_nonneg fun x => sq_nonneg _).trans h.2.2⟩
theorem within.add {f : X → ℚ} {v : Stats} (h : within f v) (k : ℚ) (hk : 0≤k) :
    within (fun x => f x+k) ⟨v.m+k,v.t+2*v.m*k+k^2⟩ := by
  refine ⟨fun x => add_nonneg (h.1 x) hk,?_,?_⟩
  · rw [umean_add,umean_const]
    exact add_le_add h.2.1 le_rfl
  simp only [add_sq,umean_add,umean_mul_right,umean_mul_left,umean_const]
  exact add_le_add (add_le_add h.2.2
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h.2.1 (by norm_num)) hk)) le_rfl
theorem within.total {I : Type} {S : Finset I} {g : I → X → ℚ} {v : Stats}
    (h : ∀ i ∈ S, within (g i) v) :
    within (fun x => ∑ i ∈ S, g i x) ⟨S.card*v.m,S.card^2*v.t⟩ := by
  refine ⟨fun x => sum_nonneg fun i hi => (h i hi).1 x,?_,
    commonSecond S g v.t (fun i hi => (h i hi).2.2)⟩
  rw [umean_sum]
  exact (sum_le_sum fun i hi => (h i hi).2.1).trans (by rw [sum_const,nsmul_eq_mul])

theorem poolStats {q : ℕ} {S : Finset (Fin q)} {P : Pool q} {r : Rates}
    (h : Fits S r P) (s : ℚ) (hs : 0 ≤ s) :
    within (fun x => s+pooled S P x) (stats r S.card Sᶜ.card s) := by
  have nn (x) : 0 ≤ pooled S P x := sum_nonneg fun j hj =>
    (h.pos j hj _).1.trans (h.value j hj x).1
  refine ⟨fun x => add_nonneg hs (nn x),?_,?_⟩
  · rw [umean_add,umean_const]
    exact add_le_add le_rfl (firstBound h)
  simp only [add_sq,umean_add,umean_const,umean_mul_left]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (firstBound h)
    (mul_nonneg (by norm_num) hs))) (secondBound h)

def conditional (u : Stats) (w l y : ℚ) := (l+w)^2*u.t + 2*((l+w)*u.m)*(w*y)+(w*y)^2
def major (u w : Stats) (l y : ℚ) :=
    w.t*(u.t+(2*u.m+8)*y)+w.m*((2*u.t+16*u.m)*l)+(4*u.t)*l
theorem averageFirst (f : X → ℚ) (w u : Stats) (h : within f w) (hu : 0 ≤ u.m ∧ 0 ≤ u.t)
    (l y : ℚ) (hl : 0 ≤ l ∧ l ≤ 4) (hy : 0 ≤ y ∧ y ≤ 8) :
    umean X (fun x => conditional u (f x) l y) ≤ major u w l y := by
  have a := hu.1
  have b := hu.2
  have c := hl.1
  have d := hy.1
  have pt (x : X) : conditional u (f x) l y ≤
      (f x)^2*(u.t+(2*u.m+8)*y)+(f x)*((2*u.t+16*u.m)*l)+(4*u.t)*l := by
    have r := h.1 x
    have eq : (f x)^2*(u.t+(2*u.m+8)*y)+(f x)*((2*u.t+16*u.m)*l)+(4*u.t)*l -
        conditional u (f x) l y = l*u.t*(4-l) + ((f x)^2*y+2*f x*l*u.m)*(8-y) := by
      unfold conditional
      ring
    exact sub_nonneg.mp (eq.symm ▸ add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hl.2))
      (mul_nonneg (by positivity) (sub_nonneg.mpr hy.2)))
  apply (umean_mono pt).trans
  simp only [umean_add,umean_mul_right,umean_const]
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right h.2.2 (by positivity))
    (mul_le_mul_of_nonneg_right h.2.1 (by positivity))) le_rfl

theorem averageLast (u w : Stats) (hu : 0 ≤ u.m ∧ 0 ≤ u.t) (hw : 0 ≤ w.m ∧ 0 ≤ w.t)
    (l y : X → ℚ) (a b : ℚ) (hl : umean X l ≤ a) (hy : umean X y ≤ b) :
    umean X (fun x => major u w (l x) (y x)) ≤ major u w a b := by
  obtain ⟨um,ut⟩ := hu
  obtain ⟨wm,wt⟩ := hw
  simp only [major,umean_add,umean_mul_left,umean_const]
  gcongr
#print axioms averageFirst
end Early
end Window
end
end Short2755.Primary.TrioCross
