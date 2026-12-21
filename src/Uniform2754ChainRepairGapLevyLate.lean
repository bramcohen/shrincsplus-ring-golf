import Uniform2754ChainRepairGapLevyBill
import Uniform2754ChainRepairGapFreeChoice

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Plan
open Finset Forest _root_.Uniform2754.Levy
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 30000

theorem invoice_before (n b : ℕ) (v : ℕ → ℕ) (e : b ≤ 29) :
    FreeBook.invoice n b (Coins.Integers.census v) =
      FreeBook.invoice n 29 (Coins.Integers.census v) := by
  have h : 11-(40-b) = 0 := by omega
  simp [FreeBook.invoice,base,h]

def ResidualUnit (n j J R : ℕ) (q : ℚ) :=
  ∀ {i : Fin 63} (w : WindowPlan j i), w.depth = J →
    residualTest n j w R (((Icc (0:ℤ) (w.width*size J-R)).card:ℚ) * q)

theorem residual_of_claim {n j J R h d m : ℕ} {xs : List Claim}
    {v : ℕ → ℕ} {p : ℚ} (cert : Projected n 40 v)
    (price : FreeBook.invoice n 29 (Coins.Integers.census v) = p) (np : 0 ≤ p)
    (a : accepts R h xs = true) (mem : (n,d,m) ∈ xs)
    (hd : need n (j+12+J) h R = d)
    (hr : 0 < R) (hh : 0 < h) (early : j+12+J+h-1 ≤ 29) (width : (R:ℤ)*size h ≤ 1024) :
    ResidualUnit n j J R ((m:ℚ) / 2048^n * p) := by
  intro i w hw
  subst J
  refine Or.inr ⟨h,p,hr,hh,by omega,width,
    .inr ⟨early.trans (by decide),np,v,cert,?_⟩,?_⟩
  · rw [invoice_before _ _ _ early,price]
  · rw [levy_of_claim a mem hd,mul_assoc]

#print axioms residual_of_claim
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Plan
