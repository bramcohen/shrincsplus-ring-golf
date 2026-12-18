import Uniform2754ChainWarmProofTraceLagHornerInvoiceNat
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
open WarmCore.Intake (Occupancy)
open WarmCore.Intake.Light
open Send.Sleep
variable {i : Fin 28}
private theorem exchangeDebt (A : Finset Region) (B C D : Finset ℕ)
    (f : Region → ℕ → ℕ → ℕ → ℚ) :
    ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, ∑ d ∈ D, f a b c d =
    ∑ c ∈ C, ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, f a b c d := by
  calc
    _ = ∑ x ∈ A ×ˢ B, ∑ y ∈ C ×ˢ D, f x.1 x.2 y.1 y.2 := by simp only [sum_product]
    _ = ∑ y ∈ C ×ˢ D, ∑ x ∈ A ×ˢ B, f x.1 x.2 y.1 y.2 := sum_comm
    _ = _ := by simp only [sum_product]


open PhysicalSum.ChainRim (broadCost)

theorem debtPrice (q : ℕ) (d : Fin 4) (k j n c : ℕ) (m v : Mask)
    (hk : k+n≤q) (hj : j≤k) :
    rough sharedRaw.expand q d k j n c m v =
      ∑ s ∈ range (k-j+1),∑ p ∈ range (q-(k+n)+1),∑ y ∈ range (q+1),
        menuAt q d ((k,Send.Sleep.capAt q (j+n),m,v),s,p,y) *
        broadCost s (k-j) (q-c) c (q-(k+n)) p y := by
  unfold rough
  dsimp only
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [exchangeDebt]
  apply sum_congr rfl
  intro p hp
  apply sum_congr rfl
  intro y hy
  simp only [menuAt,Send.Shared.price,Send.Ticket.cost,sum_mul]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro r _
  simp only [mem_range] at hs hp hy
  rw [Send.Ticket.term_eq _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)]
  rw [abs_of_nonneg]
  · rfl
  exact div_nonneg (Nat.cast_nonneg _) (mul_nonneg (factorOk ..).le (factorOk ..).le)

#print axioms debtPrice

open _root_.Uniform2754.ChainRimWild (charge)
open PhysicalSum.ChainRim.Temperature (atRates tiers)

theorem broadHot (q c k n s j p y : ℕ) :
    broadCost s (k-j) (q-c) c (q-(k+n)) p y =
      ((p.factorial*(k-j).descFactorial s:ℕ):ℚ) *
        ((Uniform2754.ChainRimWild.charge (q-(k+n)) p:ℚ)/2048^p *
        ((hot q (s,p,y) c:ℚ) / Send.Sleep.denom q 0 0)) := by
  have eq : q-c-(p+s)=q-(c+s+p) := by omega
  unfold broadCost hot
  dsimp only
  rw [←roundedEq _ _ _ _ _ _ (by omega),eq]
  simp only [atRates,PhysicalSum.ChainRim.Temperature.tiers,PhysicalSum.ChainRim.sleepers,zero_add,Nat.sub_self,
    List.replicate_zero,List.append_nil]

theorem chargeMono {n m : ℕ} (hn : n ≤ m) (p : ℕ) : Uniform2754.ChainRimWild.charge n p ≤ Uniform2754.ChainRimWild.charge m p := by
  unfold Uniform2754.ChainRimWild.charge
  dsimp only
  apply Nat.mul_le_mul_left
  have hk : min n 3 ≤ min m 3 := by omega
  apply le_trans _ (sum_le_sum_of_subset (range_mono (Nat.succ_le_succ hk)))
  apply sum_le_sum
  intro i _
  apply Nat.mul_le_mul (Nat.choose_le_choose i hk)
  split
  · exact Nat.choose_le_choose _ (by omega)
  exact le_rfl

#print axioms broadHot
#print axioms chargeMono

open WarmCore.Intake.Light.Lag.Horner.Choice.Pool (payout payoutEq)

theorem payoutCharge (n p : ℕ) : payout n 3 p = _root_.Uniform2754.ChainRimWild.charge n p := by
  rw [payoutEq,Lag.Horner.Choice.Pool.cover,_root_.Uniform2754.ChainRimWild.charge]
  rw [show (1+4*Polynomial.X:ℕ[X])=2*Polynomial.X+(1+2*Polynomial.X) by ring,add_pow,sum_mul,finsetSum_coeff,mul_sum]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ min n 3 := by simpa using hi
  have hn : i ≤ n := by omega
  let D := (1+2*Polynomial.X:ℕ[X])
  have e : (2*Polynomial.X:ℕ[X])^i * D^(min n 3-i) * ((min n 3).choose i:ℕ[X]) * D^(n-min n 3) =
      ((min n 3).choose i:ℕ[X]) * (Polynomial.C (2^i) * (Polynomial.X^i * D^(n-i))) := by
    rw [show n-i=(min n 3-i)+(n-min n 3) by omega,pow_add,mul_pow,map_pow]
    norm_num
    ring
  rw [e,coeff_natCast_mul,coeff_C_mul,coeff_X_pow_mul']
  by_cases hip : i ≤ p
  · rw [if_pos hip,if_pos hip]
    have hr : (D^(n-i)).coeff (p-i) = (n-i).choose (p-i)*2^(p-i) := by
      simpa [D,Lag.Horner.splitFactor] using Lag.Horner.arrivals (1:ℕ) 2 (n-i) (p-i)
    rw [hr,Nat.cast_id,show (2:ℕ)^p=2^i*2^(p-i) by rw [←pow_add];congr 1;omega]
    ring
  simp [hip]

#print axioms payoutCharge
