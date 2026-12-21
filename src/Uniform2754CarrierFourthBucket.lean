import Uniform2754CarrierFourthShape
import Uniform2754CarrierBinRow

/-! For a live source and one block shape, the physical path sum is
the product of a rank price and a bucket of raw slot words. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierSupply
noncomputable section
set_option maxHeartbeats 2400000

def applies (k u : ℕ) (lo hi : ℕ → ℕ) (p : Census) (w : Block) (r : FourthMenu) :=
  accepts k u lo hi p r ∧ k = w.k ∧ r.a-k = w.fresh ∧
    p.centers = w.survivors ∧ w.early = r.menu.input.e

open scoped Classical

def bucketMass (k u : ℕ) (lo hi : ℕ → ℕ) (p : Census) (w : Block) (r : FourthMenu) :=
  if applies k u lo hi p w r then
    (r.weights p.centers : ℚ) * bucket (_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) w.marks w.early w.returns
  else 0

theorem state_path (k u : ℕ) (lo hi : ℕ → ℕ) (p : Census) (w : Block)
    (r : FourthMenu) (ws : List ℕ) :
    pathMass k u lo hi p r ws (shapeOf w) =
      if applies k u lo hi p w r then
        (r.weights p.centers : ℚ) * (if indices ws = (w.marks,w.early,w.returns)
          then ((ws.map fee).prod : ℚ) else 0)
      else 0 := by
  by_cases hit : (indices ws).2.1 = r.menu.input.e
  · by_cases he : w.early = r.menu.input.e
    · simp [applies,pathMass,shapeOf,block,massOf,he,hit,ite_and,mul_ite,Prod.ext_iff]
    · simp [applies,pathMass,he,shapeOf,block,hit,Ne.symm he]
  · simp only [pathMass,hit,and_false,if_false]
    split
    · rename_i cond
      have ne : indices ws ≠ (w.marks,w.early,w.returns) := by
        intro h
        apply hit
        rw [h]
        exact cond.2.2.2.2
      rw [if_neg ne,mul_zero]
    · rfl

theorem state_mass (k u : ℕ) (lo hi : ℕ → ℕ) (p : Census) (w : Block) (rs : List FourthMenu) :
    rawMass k u lo hi p rs (shapeOf w) =
      (rs.map (bucketMass k u lo hi p w)).sum := by
  unfold rawMass
  congr 1
  apply List.map_congr_left
  intro r _
  simp only [state_path]
  unfold bucketMass bucket
  induction _root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,Nat.cast_add]
    split <;> simp_all [mul_add]

#print axioms state_mass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fourth
