import Uniform2754OrderedPrefixZ
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 24000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

namespace OrderedPrefix

/-- Pick d ordinary owners from the remaining pool. The other ℓ occupants
of lane D are distinguished markers, with their own price. -/
theorem pickD (n d ℓ : ℕ) :
    n.choose d * (d+ℓ).factorial = n.descFactorial d * (d+ℓ).descFactorial ℓ := by
  have e : d.factorial * (d+ℓ).descFactorial ℓ = (d+ℓ).factorial := by
    simpa using Nat.factorial_mul_descFactorial (show ℓ ≤ d+ℓ by omega)
  rw [←e,Nat.descFactorial_eq_factorial_mul_choose n d]
  ring

/-- Price a row with k fixed centers, m reserved markers, f ordinary
ABC owners and i, j, ℓ markers using B, C, D respectively. -/
def sideRow (T : Rolling.Table) (H k m f i j ℓ : ℕ) : ℚ :=
  ∑ d ∈ range (H-k-m-f+1),
    ((H-k-m-f).choose d : ℚ) / 2048^d * assignABC f T (start k i j (d+ℓ))

def packedSide (T : Grid) (Q H k m f i j ℓ : ℕ) : ℚ :=
  ∑ d ∈ range (H-k-m-f+1),
    ((H-k-m-f).descFactorial d : ℚ) / 2048^d *
      (d+ℓ).descFactorial ℓ * Z T k f (d+ℓ) i j / Q

theorem side_cap {H s Q : ℕ} {L : ℕ → Rolling.Step} {T : ℕ → Grid}
    (hs : s ≤ 36) (four : s%4 = 0)
    (steps : Steps H s L (fun d => rationalGrid Q (T d)))
    (k m f i j ℓ : ℕ) (room : k+m+f ≤ H) (marks : i+j+ℓ ≤ m) :
    sideRow (rawTable s L) H k m f i j ℓ ≤
      f.factorial * packedSide (T s) Q H k m f i j ℓ := by
  rw [sideRow,packedSide,mul_sum]
  refine sum_le_sum fun d hd => ?_
  have lim := mem_range.mp hd
  refine (mul_le_mul_of_nonneg_left
    (assign_cap hs four steps k f (d+ℓ) i j (by omega))
    (by positivity : (0:ℚ) ≤ ((H-k-m-f).choose d : ℚ) / 2048^d)).trans_eq ?_
  have e := congrArg (Nat.cast : ℕ → ℚ) (pickD (H-k-m-f) d ℓ)
  simp only [Nat.cast_mul] at e
  simp only [div_eq_mul_inv]
  linear_combination
    ((f.factorial : ℚ) * Z (T s) k f (d+ℓ) i j * (2048^d)⁻¹ * (Q:ℚ)⁻¹) * e

/-- The first-use polynomial records only the numbers of marked B, C and D
visits. The marker weights stay outside the ordinary-owner count. -/
structure Term where
  i : ℕ
  j : ℕ
  ℓ : ℕ
  weight : ℚ

def Legal (m : ℕ) (z : Term) := z.i + z.j + z.ℓ ≤ m ∧ 0 ≤ z.weight

def opening (T : Rolling.Table) (H k m : ℕ) (P : ℕ → ℚ) (poly : List Term) :=
  ∑ f ∈ range (H-k-m+1), P f *
    (poly.map fun z => z.weight * sideRow T H k m f z.i z.j z.ℓ).sum

def contract (T : Grid) (Q H k m : ℕ) (P : ℕ → ℚ) (poly : List Term) :=
  ∑ f ∈ range (H-k-m+1), (P f * f.factorial) *
    (poly.map fun z => z.weight * packedSide T Q H k m f z.i z.j z.ℓ).sum

theorem opening_cap {H s Q : ℕ} {L : ℕ → Rolling.Step} {T : ℕ → Grid}
    (hs : s ≤ 36) (four : s%4 = 0)
    (steps : Steps H s L (fun d => rationalGrid Q (T d)))
    (k m : ℕ) (room : k+m ≤ H) (P : ℕ → ℚ) (positive : ∀ f, 0 ≤ P f)
    (poly : List Term) (ok : ∀ z ∈ poly, Legal m z) :
    opening (rawTable s L) H k m P poly ≤ contract (T s) Q H k m P poly := by
  unfold opening contract
  refine sum_le_sum fun f hf => ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (positive f)
  have lim := mem_range.mp hf
  induction poly with
  | nil => simp
  | cons z zs ih =>
    have yes := ok z List.mem_cons_self
    simp only [List.map_cons,List.sum_cons,mul_add]
    refine add_le_add ?_ (ih (fun u hu => ok u (List.mem_cons_of_mem _ hu)))
    rw [mul_left_comm (f.factorial : ℚ)]
    exact mul_le_mul_of_nonneg_left
      (side_cap hs four steps k m f z.i z.j z.ℓ (by omega) yes.1) yes.2

#print axioms opening_cap
end OrderedPrefix
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
