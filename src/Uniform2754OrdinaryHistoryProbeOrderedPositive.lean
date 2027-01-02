import Uniform2754HighSourceRollingPulse
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Pool
open Uniform2754.HighSource
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling


open Signed

section
section
theorem homogeneous (f : ℕ → ℚ) (r : ℚ) (k i : ℕ) :
    mix (List.replicate k (1,r)) f i =
      ∑ j ∈ range (k+1), (k.choose j:ℚ)*r^j*f (i+j) := by
  induction k generalizing i with
  | zero => simp [mix]
  | succ k ih =>
    rw [List.replicate_succ,mix,one_mul,ih,ih,mul_sum,
      sum_range_succ' (fun j => ((k+1).choose j:ℚ)*r^j*f (i+j)),

      sum_range_succ' (fun j => (k.choose j:ℚ)*r^j*f (i+j))]
    simp only [Nat.choose_zero_right,Nat.cast_one,pow_zero,mul_one,one_mul,Nat.add_zero,
      Nat.choose_succ_succ,Nat.cast_add,add_mul,Finset.sum_add_distrib]
    rw [sum_range_succ (fun j => (k.choose (j+1):ℚ)*r^(j+1)*f (i+(j+1)))]
    simp only [Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k),Nat.cast_zero,zero_mul,add_zero]
    have t (j : ℕ) : r * ((k.choose j:ℚ)*r^j*f (i+1+j)) =
        (k.choose j:ℚ)*r^(j+1)*f (i+(j+1)) := by
      rw [show i+1+j=i+(j+1) by omega,pow_succ]
      ring
    simp_rw [t]
    ring

theorem invoice (T : Rolling.Table) (c k n : ℕ) (r s : ℚ) :
    Rolling.ordered T c (List.replicate k (1,r) ++ List.replicate n (1,s)) =
    ∑ i ∈ range (k+1), (k.choose i:ℚ)*r^i *
      ∑ j ∈ range (n+1), (n.choose j:ℚ)*s^j *
        ((i+j).factorial * T (Rolling.terminal c (i+j))) := by
  rw [Rolling.ordered,←nest,homogeneous]
  simp only [Nat.zero_add,homogeneous]
end

theorem invoiceAt (T : Rolling.Table) (c k n h : ℕ) (r s : ℚ) :
    mix (List.replicate k (1,r) ++ List.replicate n (1,s))
      (fun j => (j.factorial:ℚ) * T (Rolling.terminal c j)) h =
    ∑ i ∈ range (k+1), (k.choose i:ℚ)*r^i *
      ∑ j ∈ range (n+1), (n.choose j:ℚ)*s^j *
        ((h+i+j).factorial * T (Rolling.terminal c (h+i+j))) := by
  rw [←nest,homogeneous]
  simp only [homogeneous]

theorem orderedPrefix (T : Rolling.Table) (c k n : ℕ) (r s : ℚ) (L : List (ℚ × ℚ)) :
    Rolling.ordered T c (L ++ (List.replicate k (1,r) ++ List.replicate n (1,s))) =
    mix L (fun h =>
      ∑ i ∈ range (k+1), (k.choose i:ℚ)*r^i *
        ∑ j ∈ range (n+1), (n.choose j:ℚ)*s^j *
          ((h+i+j).factorial * T (Rolling.terminal c (h+i+j)))) 0 := by
  rw [Rolling.ordered,←nest]
  exact congrArg (fun f => mix L f 0) (funext fun h => invoiceAt T c k n h r s)
end

section
def linear (x y : ℚ) (a : ℚ × ℚ) := (a.1+a.2*x,a.2*y)
def transform (x y : ℚ) (f : ℕ → ℚ) (i : ℕ) :=
  mix (List.replicate i (x,y)) f 0

theorem transport (x y : ℚ) (f : ℕ → ℚ) (L : Rolling.Rates) :
    mix L (transform x y f) 0 = mix (L.map (linear x y)) f 0 := by
  induction L generalizing f with
  | nil => rfl
  | cons a L ih =>
    have step : mix [a] (transform x y f) = transform x y (mix [linear x y a] f) := by
      funext j
      unfold transform
      rw [slide]
      simp only [mix,linear,List.replicate_succ]
      ring
    rw [List.map_cons,←lastFirst,←lastFirst (linear x y a),←nest,←nest,step,ih]

def inverse (shift : ℚ) (F : ℕ → ℚ) := transform (shift-256) 256 F

theorem rebase (e : ℚ) (f : ℕ → ℚ) :
    inverse e (atRate radius f) = transform (e-2048) 2048 f := by
  funext i
  change mix (List.replicate i (e-256,256)) (transform (1-2048*radius) (2048*radius) f) 0 = _
  rw [transport,List.map_replicate]
  have t : linear (1-2048*radius) (2048*radius) (e-256,256) = (e-2048,2048) := by
    unfold linear radius
    ext <;> ring
  rw [t]
  rfl

theorem shifted (f : ℕ → ℚ) :
    inverse 12 (atRate radius f) = Seam.diff f := by
  rw [rebase,show (12:ℚ)-2048= -2036 by norm_num]
  rfl

def feePad (e : ℚ) (a : ℚ × ℚ) := (a.1+(12-e)*a.2,a.2)

theorem restore (e : ℚ) (L : Rolling.Rates) (f : ℕ → ℚ) :
    mix L (Seam.diff f) 0 =
      mix (L.map (feePad e)) (inverse e (atRate radius f)) 0 := by
  change mix L (transform (-2036) 2048 f) 0 = _
  rw [rebase,transport,transport,List.map_map]
  have t : linear (e-2048) 2048 ∘ feePad e = linear (-2036) 2048 := by
    funext a
    simp only [Function.comp_apply,feePad,linear]
    congr 1
    ring
  rw [t]
end

theorem coeffLe (e : ℚ) (L : Rolling.Rates) (low : Rolling.ok L) (small : e ≤ 12)
    (f G : ℕ → ℚ) (cap : ∀ i,i≤L.length → inverse e (atRate radius f) i ≤ G i) :
    mix L (Seam.diff f) 0 ≤ mix (L.map (feePad e)) G 0 := by
  rw [restore e]
  apply mixLe
  · intro a ha
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp ha
    exact ⟨add_nonneg (low b hb).1 (mul_nonneg (sub_nonneg.mpr small) (low b hb).2),
      (low b hb).2⟩
  · intro i _ hi
    exact cap i (by simpa using hi)

theorem mixAgree (L : Rolling.Rates) {f F : ℕ → ℚ} (n : ℕ)
    (eq : ∀ i,i≤n+L.length → f i = F i) : mix L f n=mix L F n := by
  induction L generalizing n with
  | nil => exact eq n (by simp)
  | cons a L ih =>
    simp only [List.length_cons] at eq
    rw [mix,mix,ih n (fun i h => eq i (by omega)),ih (n+1) (fun i h => eq i (by omega))]

def positiveParts (e : ℚ) (F : ℕ → ℚ) (j : ℕ) := max 0 (inverse e F j)

theorem positiveBound (e : ℚ) (L : Rolling.Rates) (low : Rolling.ok L) (small : e ≤ 12)
    (f F : ℕ → ℚ) (eq : ∀ i,i≤L.length → atRate radius f i = F i) :
    mix L (Seam.diff f) 0 ≤ mix (L.map (feePad e)) (positiveParts e F) 0 := by
  apply coeffLe _ _ low small
  intro i hi
  apply le_trans _ (le_max_right _ _)
  unfold inverse transform
  exact le_of_eq (mixAgree _ _ (fun j hj => eq j (by simpa using (show j ≤ i by simpa using hj).trans hi)))

theorem massBound (L : Rolling.Rates) (low : Rolling.ok L) (f F : ℕ → ℚ)
    (eq : ∀ i,i≤L.length → atRate radius f i = F i) :
    mix L (Seam.diff f) 0 ≤ mix (L.map unspent) (positiveParts 0 F) 0 := by
  have h : feePad 0 = unspent := by funext a; simp [feePad,unspent]
  rw [←h]
  exact positiveBound 0 L low (by norm_num) f F eq
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
