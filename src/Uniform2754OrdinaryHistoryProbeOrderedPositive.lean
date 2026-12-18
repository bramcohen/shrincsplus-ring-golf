import Uniform2754OrdinaryHistoryProbeOrderedNewton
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

#print axioms positiveBound
#print axioms massBound
end Seam.Pool
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
