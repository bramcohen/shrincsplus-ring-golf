import Uniform2754LightMatrixStock
import Uniform2754LightPairedInvoice

/-! UNTESTED. The shared base supply prices both cached transitions and the final two-tag root independently of the stored tag digits. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
open Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.Duty.LatePair.Joint
open Paired.Duty.Numeric Reuse Reuse.Later
open _root_.Uniform2754.LightRecordCeiling
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
namespace FittedLoad


def stockMenu (F : FittedLoad) (tags : Tags) (slots : Fin 3 → ℕ → ℕ) (i : Fin 3) (b : ℕ) :=
  if b = 1 then FitMenu.twoTagMenu (F.base i 5) (slots i)
  else FitMenu.cached (F.base i) (tags i) (6-b)

def stockContinuation (F : FittedLoad) (t : Fin 28) (tags : Tags)
    (slots : Fin 3 → ℕ → ℕ) (i : Fin 3) (S : ℕ → FitMenu.MatrixSupply) : Continuations :=
  fun b h => FitMenu.kernelPrice (t.val+1) (F.stockMenu tags slots i b) ((S b).lanes h)

theorem MatrixStock.prices {F : FittedLoad} {q : ℕ} {i : Fin 3} {S : ℕ → FitMenu.MatrixSupply}
    (ok : F.MatrixStock q i S) (t : Fin 28) (size : t.val+1 ≤ q)
    (tags : Tags) (slots : Fin 3 → ℕ → ℕ) :
    (∀ m < 5, ∀ h, FitMenu.WeightValid (Event.width i) (7-(m+1)) (t.val+1)
      (FitMenu.cached (F.base i) (tags i) m) h true
      (F.stockContinuation t tags slots i S (7-(m+1)) h)) ∧
    (∀ h, FitMenu.WeightRoot (Event.width i) 1 (t.val+1)
      (FitMenu.twoTagMenu (F.base i 5) (slots i)) h true
      (F.stockContinuation t tags slots i S 1 h)) := by
  constructor
  · intro m hm h
    have index : 6-(7-(m+1)) = m := by omega
    have menu : F.stockMenu tags slots i (7-(m+1)) = FitMenu.cached (F.base i) (tags i) m := by
      rw [stockMenu, if_neg (by omega), index]
    unfold stockContinuation
    rw [menu]
    apply FitMenu.KernelValid.weights
    apply ((ok (7-(m+1)) (by omega) (by omega)).seen h).transfer size
    intro g _
    rw [index]
    exact ⟨rfl, rfl⟩
  · intro h
    have valid : FitMenu.KernelValid (Event.width i) 1 (t.val+1)
        (FitMenu.twoTagMenu (F.base i 5) (slots i)) h true ((S 1).lanes h) :=
      ((ok 1 (by decide) (by decide)).seen h).transfer size (fun _ _ => ⟨rfl, rfl⟩)
    exact valid.root

#print axioms MatrixStock.prices
end FittedLoad
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Sources
