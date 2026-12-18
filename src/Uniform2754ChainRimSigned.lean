import Uniform2754ChainRimShort
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack






def xCode (i : Fin 16) : Masks.Mask := fun k => Nat.testBit i.val k.val

def xSlot (x : Masks.Mask) : Fin 16 :=
  ⟨(if x 0 then 1 else 0)+(if x 1 then 2 else 0)+(if x 2 then 4 else 0)+(if x 3 then 8 else 0),
    by split_ifs <;> decide⟩

def maskFlags : Fin 16 ≃ Masks.Mask where
  toFun := xCode
  invFun := xSlot
  left_inv := by decide +kernel
  right_inv := by decide +kernel

def masked (m : Fin 16) : Mask := univ.filter fun i => m.val.testBit i.val

def signAt (m x : Fin 16) (j : ℕ) : ℤ :=
  if m.val.testBit j then (if x.val.testBit j then 1 else 0)
  else (if x.val.testBit j then -1 else 1)

def mixSign (m x : Fin 16) := signAt m x 0 * signAt m x 1 * signAt m x 2 * signAt m x 3

theorem orient (m x : Fin 16) :
    (mixSign m x:ℚ) = orientation (masked m) (maskFlags x) := by
  simp [mixSign,signAt,orientation,polarity,masked,maskFlags,xCode,Fin.prod_univ_succ]

def wordLimb (v i : ℕ) := (v >>> (560*i)) % 2^560

def signedAt (v : Fin 16 → ℕ) (m : Fin 16) (i : ℕ) :=
  ((List.finRange 16).map fun x => mixSign m x * (wordLimb (v x) i:ℤ)).sum

def unitScale (b q l t : ℕ) :=
  (16*radix b)^(q-l-t) * ((16*radix b)*4096)^(l+t) *
    q.choose t * (q-t).choose l * radix b

theorem unitPos (b q l t : ℕ) (h : l+t ≤ q) : 0 < unitScale b q l t := by
  have pos := (Paths.limits b).1
  have a := Nat.choose_pos (show t≤q by omega)
  have e := Nat.choose_pos (show l≤q-t by omega)
  unfold unitScale
  positivity

theorem unitCast (b q l t : ℕ) : (unitScale b q l t:ℚ) =
    multiplier (16*radix b) q l t * radix b := by
  simp [unitScale,multiplier,denom]

theorem wordEq (v i : ℕ) :
    wordLimb v i =
      _root_.Uniform2754.Small.Packed.limb _root_.Uniform2754.ChainRimPack.scale v i := by
  rw [wordLimb,Nat.shiftRight_eq_div_pow,pow_mul]
  rfl

theorem signedAtEq (u : ℕ) (b : Fin 11) (n : ℕ)
    (p : ∀ x, Profile u b n (16*radix b.val) x) (v : Fin 16 → ℕ)
    (m : Fin 16) (q k l t j : ℕ) (hq : q≤28) (h : k+l+t=q) (hj : j≤q)
    (hv : ∀ x,wordLimb (v x) (j+cell q l t) =
      wordLimb ((p (maskFlags x)).packed q) (j+cell q l t)) :
    (signedAt v m (j+cell q l t):ℚ) =
      unitScale b.val q l t * axis u b (masked m) n k l t j := by
  rw [unitCast,mul_assoc,←aggregateAxis p _ _ _ _ _ _ (by unfold radix;split_ifs <;> decide)
    hq h hj,←maskFlags.sum_comp]
  unfold signedAt
  rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange]
  simp only [Int.cast_sum,Int.cast_mul,Int.cast_natCast,orient,hv,wordEq]

def fits (z : ℤ) (d unit amount : ℕ) : Bool :=
  decide (z * unit ≤ (d:ℤ) * amount)

theorem boundedSigned {z : ℤ} {d unit amount : ℕ} {res : ℚ}
    (hz : (z:ℚ) = d * res) (hd : 0 < d) (hu : 0 < unit) (h : fits z d unit amount) :
    max 0 res ≤ amount/(unit:ℚ) := by
  apply max_le (by positivity)
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < (d:ℚ) by positivity)
  rw [← mul_assoc,←hz]
  have hr := of_decide_eq_true h
  exact_mod_cast hr

def lane (a b : ℤ) (z : Bool) := if z then b-a else a
def laneScale (d : ℕ) (z : Bool) := if z then d*2 else d

theorem tagValid {a b : ℤ} {u : ℕ} {w : Fin 11} {m : Mask} {k l t j unit amount : ℕ}
    (A : (a:ℚ) = unitScale w.val (k+l+t) l t * axis u w m 0 k l t j)
    (B : (b:ℚ) = unitScale w.val (k+l+t) l t * axis u w m 2 k l t j)
    (hu : 0 < unit) (z : Bool)
    (ok : fits (lane a b z) (laneScale (unitScale w.val (k+l+t) l t) z) unit amount) :
    max 0 (splitTag u w m k l t j z) ≤ amount / (unit:ℚ) := by
  refine boundedSigned ?_ ?_ hu ok
  · cases z
    · exact A
    simp only [lane,laneScale,splitTag,if_true,Int.cast_sub,A,B,Nat.cast_mul,Nat.cast_ofNat]
    ring
  have h := unitPos w.val (k+l+t) l t (by omega)
  cases z <;> simp [laneScale,h]

