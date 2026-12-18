import TrioWindowTotal
import TrioWindowPath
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
variable (i : Fin 31) (D : Finset (Fin (load i))) (o : Fin (load i) → ℕ)
    (B : (Fin (load i) → Suf) → Helpers i)
    (R : (Fin (load i) → Suf) → Matrix (load i))
def conditioned := ∀ x j, (wire (B x j)).val =
    if j ∈ D then o j else 32768*o j+(x j).val
theorem actualCover (hi : layer i=0) (hD : D.card=4) (h : conditioned i D o B) (x : Fin (load i) → Suf) :
    ((lateKeys i (B x) (R x)).card:ℚ) ≤ 24+Dᶜ.card + ∑ e ∈ Dᶜ ×ˢ Dᶜ,
      edge D (fun j => o j/16%2049) (fun j => (2*(o j/2%2049)+o j%2)%512) o e x := by
  apply le_trans _ (totalEdge D _ _ _ _ hD)
  have u : drawU D (fun j => o j/16%2049) o x = fun j => u40 (B x j) := by
    funext j
    unfold drawU u40 at40
    rw [h x j]
    split
    · rfl
    rw [show (32768*o j+(x j).val)/16=2048*o j+(x j).val/16 by omega]
  have a : drawA D (fun j => (2*(o j/2%2049)+o j%2)%512) o x = fun j => finalOwner (B x j) := by
    funext j
    unfold drawA finalOwner atEnd
    rw [h x j]
    split
    · rfl
    rw [show (32768*o j+(x j).val)/2=16384*o j+(x j).val/2 by omega,
        show (32768*o j+(x j).val)%2=(x j).val%2 by omega]
  unfold covered
  rw [u,a]
  unfold row
  exact_mod_cast windowCount i (B x) (R x) hi

theorem actualSecond (hi : layer i=0) (hD : D.card=4) (h : conditioned i D o B) :
    umean (Fin (load i) → Suf) (fun x => ((lateKeys i (B x) (R x)).card:ℚ)^2) ≤ bound Dᶜ.card := by
  apply le_trans _ (conditionalEdge D Dᶜ (fun j => o j/16%2049)
    (fun j => (2*(o j/2%2049)+o j%2)%512) o hD)
  exact umean_mono fun x => pow_le_pow_left₀ (by positivity) (actualCover i D o B R hi hD h x) 2

theorem prices :
    bound 12 ≤ 2870 ∧ bound 13 ≤ 3237 ∧ bound 14 ≤ 3642 ∧
    (2870:ℚ)*(20^2+(2*20+12)*12*15*12/2048)*59584 ≤ squareCeiling 16 ∧
    (3237:ℚ)*(21^2+(2*21+13)*13*16*12/2048)*69013 ≤ squareCeiling 17 ∧
    (3642:ℚ)*(22^2+(2*22+14)*14*17*12/2048)*79596 ≤ squareCeiling 18 := by decide +kernel
#print axioms actualSecond
#print axioms prices
end Window
end
end Short2755.Primary.TrioCross
