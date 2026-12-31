import Uniform2752QuietIterate
namespace Short2755.Primary.RootGame.Alias29.Reentry
open Finset
set_option autoImplicit false
set_option maxHeartbeats 400000
def Le (p q : ℕ → ℕ) : Prop := ∀ r, r < 2049 → p r ≤ q r
def vadd (p q : ℕ → ℕ) : ℕ → ℕ := fun r => p r + q r
def vsmul (k : ℕ) (p : ℕ → ℕ) : ℕ → ℕ := fun r => k * p r
theorem U_le (c : ℕ) {p q : ℕ → ℕ} (h : Le p q) : Le (U c p) (U c q) := by
 intro r _
 simp only [U]
 exact Nat.add_le_add (h _ (Nat.mod_lt _ (by decide))) (h _ (Nat.mod_lt _ (by decide)))
theorem Ui_le (cs : List ℕ) : ∀ {p q : ℕ → ℕ}, Le p q → Le (Ui cs p) (Ui cs q) := by
 induction cs with
 | nil => intro p q h; exact h
 | cons c cs ih => intro p q h; exact ih (U_le c h)
theorem U_add (c : ℕ) (p q : ℕ → ℕ) : U c (vadd p q) = vadd (U c p) (U c q) := by
 funext r
 simp only [U, vadd]
 omega
theorem U_smul (c k : ℕ) (p : ℕ → ℕ) : U c (vsmul k p) = vsmul k (U c p) := by
 funext r
 simp only [U, vsmul]
 exact (Nat.mul_add k _ _).symm
theorem Ui_add (cs : List ℕ) : ∀ (p q : ℕ → ℕ), Ui cs (vadd p q) = vadd (Ui cs p) (Ui cs q) := by
 induction cs with
 | nil => intro p q; rfl
 | cons c cs ih => intro p q; simp only [Ui]; rw [U_add]; exact ih _ _
theorem Ui_smul (cs : List ℕ) (k : ℕ) : ∀ (p : ℕ → ℕ), Ui cs (vsmul k p) = vsmul k (Ui cs p) := by
 induction cs with
 | nil => intro p; rfl
 | cons c cs ih => intro p; simp only [Ui]; rw [U_smul]; exact ih _
#print axioms Ui_le
#print axioms Ui_add
#print axioms Ui_smul
end Short2755.Primary.RootGame.Alias29.Reentry
