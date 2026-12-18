import Uniform2754ChainRadiusProofGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

abbrev Summary8 := Data8 × Data8
def codesBill (freq : Code → ℕ) : List Code → (Summary8 → ℕ) → ℕ
  | [],F => F 0
  | c::cs,F => ∑ k ∈ range (freq c+1), (freq c).choose k * (c.1^k *
      codesBill freq cs (fun x => F (k • (feature c,feature c) + x)))

inductive Reached (freq : Code → ℕ) : List Code → Summary8 → Prop where
  | zero : Reached freq [] 0
  | add {cs : List Code} {c : Code} {x : Summary8} {k : ℕ}
      (ok : k ∈ range (freq c + 1)) (tail : Reached freq cs x) :
      Reached freq (c::cs) (k • (feature c,feature c) + x)

theorem forward (freq : Code → ℕ) (cs : List Code) (scale : ℕ)
    (F : Summary8 → ℚ) (M : Summary8 → ℕ)
    (bound : ∀ x, Reached freq cs x → F x * scale ≤ (M x : ℚ)) :
    binSum (cs.map fun c => (freq c,unpack c)) F * scale ≤ (codesBill freq cs M : ℚ) := by
  induction cs generalizing F M with
  | nil => exact bound 0 .zero
  | cons c cs ih =>
    rw [List.map_cons,binSum,codesBill,sum_mul,Nat.cast_sum]
    apply sum_le_sum
    intro k hk
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by change 0 ≤ (c.1:ℚ)^k; positivity)
    exact ih _ _ fun x hx => bound _ (.add hk hx)

def forwardingTotal (freq : Code → ℕ) (M : Mask → Summary8 → ℕ) :=
  ∑ v : Mask, codesBill freq ten (M v)

def priceRow (u : ℕ) (d : Fin 4) (m : Mask) (g : Fin n → Status) (r : Fin n → Choice) :=
  radiusTab u d m r (Cohorts.live (afterwards 7 g defer r)).card
    (stats d g r (afterwards 7 g defer r) (univ \ Cohorts.live (afterwards 7 g defer r)))

theorem integerBound (u : ℕ) (h : Paired.History2754Arrival.domain 7 g)
    (scale : ℕ) (hp : 0 < scale) (M : Mask → Summary8 → ℕ)
    (pay : ∀ v (x : Summary8), Reached (tenFrequency d g r) ten x → x.1 .count < 26 → priceRow u d m g r v x * scale ≤ (M v x : ℚ)) :
    total8 T u (radiusPrice d m g r) ≤ (forwardingTotal (tenFrequency d g r) M : ℚ) / scale := by
  rw [totalGrouped _ h,le_div_iff₀ (by positivity : (0:ℚ)<scale)]
  unfold grouped forwardingTotal
  rw [sum_mul,Nat.cast_sum]
  apply sum_le_sum
  intro v _
  apply forward
  intro x hx
  by_cases small : x.1 .count < 26
  · exact pay v x hx small
  rw [omitted _ _ _ _ _ (not_lt.mp small),zero_mul]
  positivity

#print axioms integerBound
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
