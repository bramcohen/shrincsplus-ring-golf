import Uniform2754CarrierThirdShape
import Uniform2754CarrierBinRow

/-! For a live source and one block shape, the physical path sum is
the product of a rank price and a bucket of raw slot words. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
open Finset _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierRawMenu
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierAccept
open OrbitLimits.Suffix.AnyCut.Coins.Account.CarrierSupply
noncomputable section
set_option maxHeartbeats 2400000

def applies (T : Table) (L k i x b c : ℕ) (w : Block) (r : ThirdMenu) :=
  x ≤ L ∧ i ≤ r.a ∧ b ≤ L ∧ c ≤ L ∧ T (state i x b c) * 2^144 ≤ r.incoming L i x b c ∧
    k = w.k ∧ r.a-k = w.fresh ∧ i = w.survivors ∧ w.early = r.menu.input.e

open scoped Classical in
def bucketMass (T : Table) (L k i x b c : ℕ) (w : Block) (r : ThirdMenu) :=
  if applies T L k i x b c w r then
    (r.weights i : ℚ) * bucket (_root_.Uniform2754.CarrierRawMenu.paths r.menu.input.fs r.a) w.marks w.early w.returns
  else 0

open scoped Classical in
theorem state_path (T : Table) (L k i x b c : ℕ) (w : Block) (r : ThirdMenu) (ws : List ℕ) :
    pathMass T L k (state i x b c) r ws (shapeOf w) =
      if applies T L k i x b c w r then
        (r.weights i : ℚ) * (if indices ws = (w.marks,w.early,w.returns)
          then ((ws.map fee).prod : ℚ) else 0)
      else 0 := by
  by_cases hit : (indices ws).2.1 = r.menu.input.e
  · rw [pathMass,if_pos hit]
    by_cases fits : x ≤ L ∧ i ≤ r.a ∧ b ≤ L ∧ c ≤ L
    · rw [sum_eq_single_of_mem x (mem_range.mpr (by omega)),
        sum_eq_single_of_mem i (mem_range.mpr (by omega)),
        sum_eq_single_of_mem b (mem_range.mpr (by omega)),
        sum_eq_single_of_mem c (mem_range.mpr (by omega))]
      · obtain ⟨hx,hi,hb,hc⟩ := fits
        by_cases he : w.early = r.menu.input.e
        · simp [applies,hx,hi,hb,hc,shapeOf,block,massOf,he,hit,ite_and,mul_ite,
            Prod.ext_iff]
        · simp [applies,he,shapeOf,block,hit,Ne.symm he]
      · intro y _ hy
        simp [state,Ne.symm hy]
      · intro y _ hy
        simp [state,Ne.symm hy]
      · intro y _ hy
        simp [state,Ne.symm hy]
      · intro y _ hy
        simp [state,Ne.symm hy]
    · rw [if_neg (by unfold applies; tauto)]
      refine sum_eq_zero fun a ha => sum_eq_zero fun j hj =>
        sum_eq_zero fun u hu => sum_eq_zero fun v hv => ?_
      have ne : state i x b c ≠ state j a u v := by
        simp only [mem_range] at ha hj hu hv
        simp only [state,ne_eq,Census.mk.injEq]
        omega
      simp [ne]
  · rw [pathMass,if_neg hit]
    split
    · rename_i cond
      have ne : indices ws ≠ (w.marks,w.early,w.returns) := by
        intro h
        apply hit
        rw [h]
        exact cond.2.2.2.2.2.2.2.2
      rw [if_neg ne,mul_zero]
    · rfl

theorem state_mass (T : Table) (L k i x b c : ℕ) (w : Block) (rs : List ThirdMenu) :
    rawMass T L k (state i x b c) rs (shapeOf w) =
      (rs.map (bucketMass T L k i x b c w)).sum := by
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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.TwoPool
