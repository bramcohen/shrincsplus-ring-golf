import Uniform2754HighSourceRollingRecurrence
import Uniform2754HighSourceRollingPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 13000
section
section
open Finset
def run : List Step → Table → Table
  | [],T => T
  | S::L,T => roll S (run L T)

theorem runMono (L : List Step) {T U : Table} (z : Census)
    (le : ∀ p,p.load≤z.load → T p ≤ U p) : run L T z ≤ run L U z := by
  induction L generalizing z with
  | nil => exact le _ le_rfl
  | cons S L ih =>
    rw [run,run]
    exact rollMono S z fun p _ m => ih p fun q l => le q (l.trans m)

theorem closed (L : List Step) {T U : Table} (z : Census)
    (eq : ∀ p,p.load≤z.load → T p=U p) : run L T z=run L U z :=
  le_antisymm (runMono L z fun p l => (eq p l).le) (runMono L z fun p l => (eq p l).ge)

def seed (F : ℕ → ℕ → ℚ) : Table := fun p =>
  if p.a=0 ∧ p.c=0 ∧ p.d=0 then F p.centers p.b else 0

theorem atSeed (F : ℕ → ℕ → ℚ) (k h : ℕ) : seed F (terminal k h)=F k h := by
  simp [seed,terminal]

theorem seedMono (L : List Step) {F G : ℕ → ℕ → ℚ} (z : Census)
    (le : ∀ k h,k+h≤z.load → F k h ≤ G k h) :
    run L (seed F) z ≤ run L (seed G) z := by
  apply runMono
  intro p m
  unfold seed
  split
  · exact le _ _ (by unfold Census.load at m ⊢;omega)
  exact le_rfl

def cap (F : ℕ → ℕ → ℚ) (k h : ℕ) := max 0 (F k h / h.factorial)

theorem capGood (F : ℕ → ℕ → ℚ) : good (seed (cap F)) := by
  intro p
  unfold seed
  split
  · exact le_max_left _ _
  exact le_rfl

theorem capPrice (F : ℕ → ℕ → ℚ) (k h : ℕ) :
    F k h ≤ h.factorial*seed (cap F) (terminal k h) := by
  rw [atSeed,mul_comm]
  have a : (0:ℚ)<h.factorial := by positivity
  exact (div_le_iff₀ a).mp (le_max_right _ _)

theorem attain {F G : ℕ → ℕ → ℚ} (L : List Step) (z : Census)
    (low : ∀ k h,k+h≤z.load → 0≤G k h)
    (fits : ∀ k h,k+h≤z.load → F k h ≤ h.factorial*G k h) :
    run L (seed (cap F)) z ≤ run L (seed G) z := by
  apply seedMono
  intro k h m
  have a : (0:ℚ)<h.factorial := by positivity
  exact max_le (low k h m) ((div_le_iff₀ a).mpr (by rw [mul_comm];exact fits k h m))
#print axioms capPrice
#print axioms attain
end

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple Signed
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

open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Signed
def atRate (r : ℚ) (f : ℕ → ℚ) (j : ℕ) :=
  mix (List.replicate j (1-2048*r,2048*r)) f 0

theorem moveDiff (f : ℕ → ℚ) (j : ℕ) :
    Seam.diff (fun i => f (i+1)) j =
    mix (List.replicate j (-2036,2048)) f 1 := by
  have a (L : Rates) (k : ℕ) : mix L (fun i => f (i+1)) k=mix L f (k+1) := by
    induction L generalizing k with
    | nil => rfl
    | cons x L ih => simp only [mix,ih]
  exact a _ 0

theorem rotate (r : ℚ) (f : ℕ → ℚ) :
    mix [(1-12*r,r)] (Seam.diff f) = Seam.diff (mix [(1-2048*r,2048*r)] f) := by
  funext j
  unfold Seam.diff
  rw [slide]
  simp only [mix,List.replicate_succ]
  ring

theorem vertexRate (r : ℚ) (f : ℕ → ℚ) (j : ℕ) :
    vertex r (Seam.diff f) j=atRate r f j := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    unfold vertex at *
    unfold atRate at *
    rw [List.replicate_succ,List.replicate_succ,←lastFirst,←lastFirst (1-2048*r,2048*r),
      ←nest,←nest,rotate,ih]

theorem mixed (L : Rates) (r : ℚ) (hr : 0<r) (c : ceiling r L)
    (f : ℕ → ℚ) (T : Table) (k : ℕ)
    (h : ∀ j,j≤L.length → atRate r f j ≤ charge r (fun i => i.factorial*T (terminal k i)) j) :
    mix L (Seam.diff f) 0 ≤ ordered T k (L.map unspent) := by
  exact vertices r hr L c _ _ (fun j b => by rw [vertexRate];exact h j b)
#print axioms mixed
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
