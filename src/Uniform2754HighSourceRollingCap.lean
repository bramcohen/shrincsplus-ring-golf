import Uniform2754HighSourceRollingRecurrence
import Uniform2754HighSourceRollingPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open Finset
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 13000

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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
