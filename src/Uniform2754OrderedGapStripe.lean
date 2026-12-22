import Uniform2754OrderedGapRadix
import Uniform2754OrderedGapSuffix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch Prefix.Mixed _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option exponentiation.threshold 512

def stripe (a L T : ℕ) (f : ℕ → ℤ) : ℤ :=
  ∑ j ∈ range L, f (a+j)*(T:ℤ)^j

theorem stripe_read (a L j u b x y : ℕ) (i : Bool) (z : Port)
    (h : a+L+x+y ≤ 25) (hj : j < L) :
    unpack ((2^496)^25)
      (stripe a L ((2^496)^25) (fun k => signedPort u b k i z x y (2^496))).toNat j =
    portCode u b (a+j) i z x y (2^496) := by
  simp only [stripe,signed_port,←Nat.cast_pow,←Nat.cast_mul,←Nat.cast_sum,Int.toNat_natCast]
  refine extract _ (by positivity) L (fun t => portCode u b (a+t) i z x y (2^496)) ?_ j hj
  intro t ht
  have p := port_small u b (a+t) i z x y (by omega)
  rw [port_encode] at p ⊢
  exact (RapidRank.polyDigits _ _ _ p).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem stripe_flow (a L j u b n x y s : ℕ) (i : Bool) (z : Port)
    (h : a+L+x+y ≤ 25) (hj : j < L) (l : a+j+x+y ≤ n) (hs : s ≤ a+j+x+y) :
    flow u b n (a+j) i z s x y =
    (unpack (2^496) (unpack ((2^496)^25)
      (stripe a L ((2^496)^25) (fun k => signedPort u b k i z x y (2^496))).toNat j) s:ℚ) /
        denominator b (a+j+x+y) := by
  rw [stripe_read _ _ _ _ _ _ _ _ _ h hj,single_read _ _ _ _ _ _ _ _ _ l hs (by omega),
    signed_port,Int.toNat_natCast]
#print axioms stripe_flow

namespace Suffix
open _root_.Alias29 _root_.Alias29.PairLite

def ladder (a L T c : ℕ) := c^a * PairLite.series (T*c) L

theorem ladder_eq (a L T c : ℕ) :
    ladder a L T c = ∑ j ∈ range (L+1), c^(a+j)*T^j := by
  rw [ladder,RapidRank.seriesEq,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [pow_add,mul_pow];ring

variable (u b R : ℕ) (m d : Masks.Mask) (a L T : ℕ)
def fused (l z w : ℕ) : ℤ :=
  plane fun x y =>
    let c := charge u b R m d x y z w
    if c=0 then 0 else c *
      (ladder a L T (PairLite.center b R x y z w) * left u b R x y z w ^ l : ℕ)

theorem fused_eq (l z w : ℕ) :
    stripe a (L+1) T (fun k => moment u b R m d k l z w) =
      fused u b R m d a L T l z w := by
  simp only [stripe,moment,fused,plane_eq,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  split
  · simp
  simp only [ladder_eq,sum_mul,Nat.cast_sum,mul_sum,Nat.cast_mul,Nat.cast_pow]
  refine sum_congr rfl fun j _ => ?_
  ring

def tile (n : Bool → ℕ) : ℤ :=
  let h := PairLite.roleCount m true
  let l := PairLite.roleCount m false
  let c := fall (n true) h * fall (n false) l
  if c=0 then 0 else (c:ℤ) * plane fun z w =>
    fused u b R m d a L T (n false-l) z w * (right u b R z w ^ (n true-h) : ℕ)

theorem tile_eq (n : Bool → ℕ) :
    stripe a (L+1) T (fun k => rankEval u b k n false R m d) =
      tile u b R m d a L T n := by
  simp only [stripe,←table_eq,table,tile,plane_eq]
  split
  · simp
  simp only [←fused_eq,stripe,sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun j _ => ?_
  ring
#print axioms tile_eq
def bank (u b x y a L R T : ℕ) (i : Bool) (z : Port) : ℤ :=
  ∑ d : Mask, if port i d=z then
    (if (needMask i d).Nonempty then 1 else 4 : ℤ) *
    tile u b R (masksEquiv (needMask i d)) (masksEquiv d) a L T (counts x y) else 0

theorem bank_eq (u b x y : ℕ) (i : Bool) (z : Port) :
    stripe a (L+1) T (fun k => signedPort u b k i z x y R) =
    bank u b x y a L R T i z := by
  simp only [stripe,signedPort,bank,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  by_cases hz : port i e=z
  · simp only [if_pos hz,←tile_eq,stripe,mul_sum,mul_assoc]
  simp [hz]

theorem bank_flow (u b x y n j s : ℕ) (i : Bool) (z : Port)
    (h : a+L+x+y ≤ 24) (hj : j ≤ L) (l : a+j+x+y ≤ n) (hs : s ≤ a+j+x+y) :
    flow u b n (a+j) i z s x y =
    (unpack (2^496) (unpack ((2^496)^25)
      (bank u b x y a L (2^496) ((2^496)^25) i z).toNat j) s:ℚ) /
        denominator b (a+j+x+y) := by
  rw [←bank_eq]
  exact stripe_flow _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) l hs
#print axioms bank_flow
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
