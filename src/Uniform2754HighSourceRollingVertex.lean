import Uniform2754HighSourceRollingCap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple Signed
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 13000

def ceiling (r : ℚ) (L : Rates) :=
  ∀ x ∈ L,0≤x.2 ∧ x.2≤r*(unspent x).1

def vertex (r : ℚ) (f : ℕ → ℚ) (j : ℕ) :=
  mix (List.replicate j (1-12*r,r)) f 0
def charge (r : ℚ) (g : ℕ → ℚ) (j : ℕ) :=
  mix (List.replicate j (1,r)) g 0

theorem swap (x y : ℚ × ℚ) (L : Rates) (f : ℕ → ℚ) (i : ℕ) :
    mix (x::y::L) f i = mix (y::x::L) f i := by simp only [mix];ring

theorem lastFirst (x : ℚ × ℚ) (L : Rates) (f : ℕ → ℚ) (i : ℕ) :
    mix (L ++ [x]) f i = mix (x::L) f i := by
  induction L generalizing i with
  | nil => rfl
  | cons y L ih => rw [List.cons_append,swap x y,mix,mix,ih,ih]

theorem nest (L R : Rates) (f : ℕ → ℚ) (i : ℕ) :
    mix L (mix R f) i = mix (L++R) f i := by
  induction L generalizing i with
  | nil => rfl
  | cons a L ih => rw [List.cons_append,mix,mix,ih,ih]

theorem slide (L : Rates) (r : ℚ × ℚ) (f : ℕ → ℚ) (i : ℕ) :
    mix L (mix [r] f) i = r.1 * mix L f i + r.2 * mix L f (i+1) := by
  rw [nest,lastFirst,mix]

theorem vertices (r : ℚ) (hr : 0<r) (L : Rates) (cap : ceiling r L)
    (f g : ℕ → ℚ) (h : ∀ j,j≤L.length → vertex r f j ≤ charge r g j) :
    mix L f 0 ≤ mix (L.map unspent) g 0 := by
  induction L generalizing f g with
  | nil => exact h 0 le_rfl
  | cons a L ih =>
    have w := cap a (by simp)
    have u : ceiling r L := fun x m => cap x (by simp [m])
    have e := ih u f g (fun j m => h j (by simp;omega))
    have v := ih u (mix [(1-12*r,r)] f) (mix [(1,r)] g) (by
      intro j m
      have b := h (j+1) (by simpa)
      simpa only [vertex,charge,nest,lastFirst,List.replicate_succ] using b)
    rw [slide,slide] at v
    have p : 0≤(unspent a).1-a.2/r := sub_nonneg.mpr ((div_le_iff₀ hr).mpr
      (by rw [mul_comm];exact w.2))
    have q : 0≤a.2/r := div_nonneg w.1 hr.le
    have a0 := add_le_add (mul_le_mul_of_nonneg_left e p) (mul_le_mul_of_nonneg_left v q)
    simp only [List.map_cons,mix,unspent] at a0 ⊢
    field_simp at a0
    apply (mul_le_mul_iff_right₀ hr).mp
    linarith only [a0]
#print axioms vertices
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
