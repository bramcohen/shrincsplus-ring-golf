import TrioEarlyFit
import TrioEarlyRow
import TrioEarlyStart
namespace Short2755.Primary.TrioCross
noncomputable section
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
variable {X I : Type} [Fintype X] [Nonempty X]
theorem productMoment (f g : X → ℚ) (w z : ℚ)
    (hw : 0<w) (hz : 0<z)
    (a : umean X (fun x => (f x)^2) ≤ w^2)
    (b : umean X (fun x => (g x)^2) ≤ z^2) :
    umean X (fun x => f x*g x) ≤ w*z := by
  have pt (x : X) : 2*w*z*(f x*g x) ≤ z^2*f x^2 + w^2*g x^2 := by
    nlinarith only [sq_nonneg (z*f x-w*g x)]
  have h := umean_mono pt
  rw [umean_add,umean_mul_left,umean_mul_left,umean_mul_left] at h
  apply (mul_le_mul_iff_right₀ (show 0 < 2*w*z by positivity)).mp
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left a (sq_nonneg _))
     (mul_le_mul_of_nonneg_left b (sq_nonneg _))).trans (le_of_eq (by ring)))
theorem squareSum (S : Finset I) (f : I → X → ℚ) (w : I → ℚ)
    (pos : ∀ i ∈ S, 0 < w i)
    (h : ∀ i ∈ S, umean X (fun x => (f i x)^2) ≤ (w i)^2) :
    umean X (fun x => (∑ i ∈ S, f i x)^2) ≤ (∑ i ∈ S, w i)^2 := by
  simp only [pow_two,sum_mul,mul_sum,umean_sum]
  exact sum_le_sum fun i hi => sum_le_sum fun j hj =>
    productMoment (f j) (f i) _ _ (pos j hj) (pos i hi) (h j hj) (h i hi)
theorem addMoment (f g : X → ℚ) (w z : ℚ)
    (hw : 0<w) (hz : 0<z)
    (a : umean X (fun x => (f x)^2) ≤ w^2)
    (b : umean X (fun x => (g x)^2) ≤ z^2) :
    umean X (fun x => (f x+g x)^2) ≤ (w+z)^2 := by
  have e (a b : ℚ) : (a+b)^2=a^2+2*(a*b)+b^2 := by ring
  simp only [e,umean_add,umean_mul_left]
  exact add_le_add (add_le_add a (mul_le_mul_of_nonneg_left (productMoment f g w z hw hz a b) (by norm_num))) b
theorem commonSecond (S : Finset I) (f : I → X → ℚ) (t : ℚ)
    (h : ∀ i ∈ S, umean X (fun x => (f i x)^2) ≤ t) :
    umean X (fun x => (∑ i ∈ S, f i x)^2) ≤ S.card^2*t := by
  have pt (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      umean X (fun x => f j x*f i x) ≤ t := by
    have rel (x) : 2*(f j x*f i x) ≤ (f i x)^2+(f j x)^2 := by nlinarith only [sq_nonneg (f i x-f j x)]
    have l := umean_mono rel
    rw [umean_mul_left,umean_add] at l
    linarith only [l,h i hi,h j hj]
  simp only [pow_two,sum_mul,mul_sum,umean_sum]
  exact (sum_le_sum fun i hi => sum_le_sum (pt i hi)).trans
    (by simp [nsmul_eq_mul,mul_assoc])
end Early
end Window
end
noncomputable section
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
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
end Early
end Window
end
noncomputable section
open Windows ShrincsGolfCandidate.CodeW Credit Coverage Finset
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open Trio (Phys liftPath dest)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000
open Cert (exactMean)

namespace Window
open Trio.Joint (wire Wire encode offset)
namespace Early
def fixCount (r : Bool) : ℕ := if r then 5 else 4
def input (q : ℕ) (r : Bool) :=
   stats lRates (q-fixCount r:ℕ) (fixCount r) (if r then 1 else 0)
def output (q : ℕ) (r b : Bool) :=
   stats rRates (q-fixCount r:ℕ) (fixCount r) (if r && b then 2 else 0)
def ls (r : Bool) : ℚ := if r then 4*64/2048 else 4
def ys (r : Bool) : ℚ := if r then 8*130/2048 else 8
def allowance (q : ℕ) (r b : Bool) : ℚ :=
  if r then
    if b then (if q=16 then 611 else if q=17 then 631 else 651)/100
    else (if q=16 then 360 else if q=17 then 376 else 393)/100
  else (if q=16 then 752 else if q=17 then 802 else 852)/100
def budget (q : ℕ) := 64 + (4*(allowance q false false+allowance q false true) +
      (q-4:ℕ)*(allowance q true false+allowance q true true))
theorem positive (q : ℕ) (r b : Bool) : 0 < allowance q r b := by
  unfold allowance
  split_ifs <;> norm_num
theorem tripleBudget {q : ℕ} (hq : q=16 ∨ q=17 ∨ q=18) :
    budget q ^ 2 ≤ capA q := by rcases hq with rfl|rfl|rfl <;> decide +kernel
theorem subBudget {q : ℕ} (hq : q=16 ∨ q=17 ∨ q=18) (r b : Bool) :
    major (output q r b) (input q r) (ls r) (ys r) ≤ allowance q r b ^ 2 := by
  rcases hq with rfl|rfl|rfl <;> cases r <;> cases b <;> decide +kernel
variable {q : ℕ} (D : Finset (Fin q)) (c : Fin q)
def rand := decide (c∉D)
theorem freeSize (hD : D.card=4) :
    (free D c).card=q-fixCount (rand D c) ∧ (free D c)ᶜ.card=fixCount (rand D c) := by
  by_cases h : c∈D
  · simp [free,card_compl,h,hD,rand,fixCount]
  simp [free,card_compl,h,hD,rand,fixCount]
  omega
end Early
end Window
end
end Short2755.Primary.TrioCross
