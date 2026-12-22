import Alias29ContactsPairRankEval
import Uniform2754ChainPrefixProofPanelAvg
import Uniform2754OrderedGapFolded
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch Prefix.Mixed
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 16000

def portNum (u b k : ℕ) (p : Bool → ℕ) (m d : Mask) (s : ℕ) :=
  if s < populationSize k p + 1 then
    (if m.Nonempty then 1 else 4) * unitCoeff u b k p m false d s else 0

theorem weight_ticket (u b n k : ℕ) (i : Bool) (x y : ℕ) (d : Mask) (s : ℕ)
    (l : k+x+y ≤ n) (hs : s ≤ n) :
    (avg fun f : Bits 4 => weightAt u b n k i x y f d s) =
      (portNum u b k (counts x y) (needMask i d) d s:ℚ) /
        denominator b (k+x+y) := by
  let m := needMask i d
  let p := counts x y
  let F := fun j : ℕ => if s=j then (1:ℚ) else 0
  have e : populationSize k p = k+x+y := rfl
  have point (f : Bits 4) :
      weightAt u b n k i x y f d s =
      normalizedPrice m (stencil b f) false d F (factoryGroup k p) u b (factoryPick k p) /
        discount m := by
    rw [←dropIdle u b n k p m d (stencil b f) false F (e.le.trans l),div_right_comm,
      read_sum]
    simp only [F,mul_ite,mul_one,mul_zero]
    rw [sum_ite_eq,if_pos (mem_range.mpr (Nat.lt_succ_of_le hs))]
    rfl
  simp_rw [point]
  have mean (g : Bits 4 → ℚ) (v : ℚ) :
      (avg fun f => g f / v) = avg g / v := by
    unfold avg
    rw [←sum_div,div_right_comm]
  rw [mean _ (discount m),ticketEq,unitEq]
  simp only [F,mul_ite,mul_one,mul_zero,sum_ite_eq]
  rw [←e,←denCast]
  change _ = (portNum u b k p m d s:ℚ) / _
  unfold portNum discount
  by_cases h : m.Nonempty <;> by_cases h' : s < populationSize k p + 1 <;>
    simp only [mem_range,h,h',↓reduceIte,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat,
      Nat.cast_zero] <;> ring

open _root_.Alias29.Radix

theorem unit_fixed (u b k : ℕ) (p : Bool → ℕ) (m d : Mask) (R s : ℕ)
    (cap : natCode u b k p m false d 1 < R)
    (hs : s < populationSize k p + 1) :
    unitCoeff u b k p m false d s = unpack R (natCode u b k p m false d R) s := by
  let W := whole u b k p m false d
  let D := indexOf u b k p m
  have eq (X : ℕ) : natCode u b k p m false d X = pack X W D := by
    exact_mod_cast (natEq u b k p m false d X).trans (powerPanel u b k p m false d X)
  have bound (j : FullEvidence u b k p m) : D j < populationSize k p + 1 := by
    have z := shortDegree (factoryGroup k p) u b (stencil b j.1) m j.2
    rw [(Paired.counts k p).1] at z
    exact z
  have one : natCode u b k p m false d 1 = ∑ j, W j := by
    simp only [eq,pack,one_pow,mul_one]
  rw [one] at cap
  unfold unitCoeff
  dsimp only
  rw [one,eq,eq,recover _ W D _ bound (Nat.lt_succ_self _) _ hs,
    recover R W D _ bound cap s hs]

def flowNum (u b k : ℕ) (i : Bool) (z : Port) (s x y : ℕ) : ℕ :=
  ∑ d : Mask, if port i d=z then portNum u b k (counts x y) (needMask i d) d s else 0

theorem flow_num (u b n k : ℕ) (i : Bool) (z : Port) (s x y : ℕ)
    (l : k+x+y ≤ n) (hs : s ≤ n) :
    flow u b n k i z s x y = (flowNum u b k i z s x y : ℚ) / denominator b (k+x+y) := by
  rw [flow,avgSeries,flowNum,Nat.cast_sum,sum_div]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : port i d=z
  · simp only [h,if_true]
    exact weight_ticket u b n k i x y d s l hs
  · simp [h,avg]

#print axioms unit_fixed
#print axioms flow_num

theorem code_coeffs (u b k : ℕ) (p : Bool → ℕ) (m d : Mask) (R : ℕ) :
    natCode u b k p m false d R =
    _root_.Alias29.Radix.encode R (populationSize k p + 1) (unitCoeff u b k p m false d) := by
  let W := whole u b k p m false d
  let D := indexOf u b k p m
  let N := populationSize k p + 1
  have eq (X : ℕ) : natCode u b k p m false d X = pack X W D := by
    exact_mod_cast (natEq u b k p m false d X).trans (powerPanel u b k p m false d X)
  have bound (j : FullEvidence u b k p m) : D j < N := by
    have z := shortDegree (factoryGroup k p) u b (stencil b j.1) m j.2
    rw [(Paired.counts k p).1] at z
    exact z
  have all : ∀ j ∈ univ, D j ∈ range N := fun j _ => mem_range.mpr (bound j)
  have one : natCode u b k p m false d 1 = ∑ j, W j := by
    simp only [eq,pack,one_pow,mul_one]
  rw [eq,pack,←sum_fiberwise_of_maps_to all,_root_.Alias29.Radix.encode]
  refine sum_congr rfl fun s hs => ?_
  unfold unitCoeff
  dsimp only
  rw [one,eq,recover _ W D N bound (Nat.lt_succ_self _) s (mem_range.mp hs)]
  rw [atDegree,sum_mul]
  exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]

def portCode (u b k : ℕ) (i : Bool) (z : Port) (x y R : ℕ) :=
  ∑ d : Mask, if port i d=z then
    (if (needMask i d).Nonempty then 1 else 4) *
    natCode u b k (counts x y) (needMask i d) false d R else 0

theorem port_encode (u b k : ℕ) (i : Bool) (z : Port) (x y R : ℕ) :
    portCode u b k i z x y R =
      _root_.Alias29.Radix.encode R (k+x+y+1) (fun s => flowNum u b k i z s x y) := by
  simp only [portCode,flowNum,code_coeffs,_root_.Alias29.Radix.encode,sum_mul]
  rw [sum_comm (s:=range (k+x+y+1))]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : port i d=z
  · simp only [h,if_true,mul_sum]
    refine sum_congr rfl fun s hs => ?_
    have hs' : s < populationSize k (counts x y)+1 := mem_range.mp hs
    rw [portNum,if_pos hs',mul_assoc]
  · simp [h]

private theorem one_guard (N R s : ℕ) (g : ℕ → ℕ)
    (guard : _root_.Alias29.Radix.encode 1 N g < R) (hs : s < N) :
    unpack R (_root_.Alias29.Radix.encode R N g) s = g s := by
  simp only [_root_.Alias29.Radix.encode,one_pow,mul_one] at guard
  apply _root_.Alias29.Radix.extract R (lt_of_le_of_lt (Nat.zero_le _) guard) N g _ s hs
  intro j hj
  exact lt_of_le_of_lt (single_le_sum (f:=g) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)) guard

theorem port_read (u b k : ℕ) (i : Bool) (z : Port) (x y R s : ℕ)
    (guard : portCode u b k i z x y 1 < R) (hs : s ≤ k+x+y) :
    unpack R (portCode u b k i z x y R) s = flowNum u b k i z s x y := by
  rw [port_encode] at guard ⊢
  exact one_guard (k+x+y+1) R s (fun j => flowNum u b k i z j x y) guard (Nat.lt_succ_of_le hs)

#print axioms port_read
def signedPort (u b k : ℕ) (i : Bool) (z : Port) (x y R : ℕ) : ℤ :=
  ∑ d : Mask, if port i d=z then
    (if (needMask i d).Nonempty then 1 else 4 : ℤ) *
    rankEval u b k (counts x y) false R (masksEquiv (needMask i d)) (masksEquiv d) else 0

theorem signed_port (u b k : ℕ) (i : Bool) (z : Port) (x y R : ℕ) :
    signedPort u b k i z x y R = (portCode u b k i z x y R:ℤ) := by
  simp only [signedPort,portCode,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_mul,
    Nat.cast_one,Nat.cast_ofNat,←rankEvalEq]
  refine sum_congr rfl fun d _ => ?_
  have eq : integralCode u b k (counts x y) (needMask i d) false d R =
      (natCode u b k (counts x y) (needMask i d) false d R:ℤ) := by
    exact_mod_cast (panelInt u b k (counts x y) (needMask i d) false d R).trans
      (natEq u b k (counts x y) (needMask i d) false d R).symm
  simp only [eq]

theorem flow_digit (u b n k : ℕ) (i : Bool) (z : Port) (s x y R : ℕ)
    (l : k+x+y ≤ n) (hs : s ≤ k+x+y)
    (guard : signedPort u b k i z x y 1 < (R:ℤ)) :
    flow u b n k i z s x y =
      (unpack R (signedPort u b k i z x y R).toNat s:ℚ) / denominator b (k+x+y) := by
  rw [signed_port] at guard
  rw [flow_num _ _ _ _ _ _ _ _ _ l (hs.trans l),signed_port,Int.toNat_natCast,
    port_read _ _ _ _ _ _ _ _ _ (by exact_mod_cast guard) hs]

theorem flow_vanish (u b n k : ℕ) (i : Bool) (z : Port) (s x y : ℕ)
    (hs : k+x+y < s) (sn : s ≤ n) : flow u b n k i z s x y = 0 := by
  rw [flow_num _ _ _ _ _ _ _ _ _ (by omega) sn]
  have bad : ¬s < populationSize k (counts x y)+1 := not_lt_of_ge hs
  simp only [flowNum,portNum,if_neg bad,ite_self,sum_const_zero,Nat.cast_zero,zero_div]

#print axioms flow_digit
#print axioms flow_vanish
theorem full_kernel_bound (u b n k : ℕ) (i : Bool) (z : Port) (s : ℕ)
    {p t r : ℕ} (pop : k+p+t ≤ n) (hs : s ≤ n)
    (guard : Forward.folded (fun x y => (flowNum u b k i z s x y : ℤ)) p t * 2^61 ≤
      r * 32^p * 16^t * denominator b (k+p+t)) :
    fullKernel u b n k i z s p t ≤
      _root_.Uniform2754.Small.Packed.Columns.Directed.raw p t r := by
  have pos : 0 < radix b := (limits b).1
  unfold fullKernel
  refine Forward.normalized (by unfold denominator;positivity) ?_ guard
  intro j hj
  rw [flow_num _ _ _ _ _ _ _ _ _ (by omega) hs,Int.toNat_natCast,
    show k+j+(p-j+t)=k+p+t by omega]

#print axioms full_kernel_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
