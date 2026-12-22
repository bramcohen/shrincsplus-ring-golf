import Uniform2754OrderedGapDiagonal
import Uniform2754OrderedGapSweep

-- Uniform2754OrderedGapMoments
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Suffix
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option exponentiation.threshold 550
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

theorem axis_sum (b : ℕ) (d p : Bool) (n : ℕ) (g : ℕ → ℕ → Bool → ℕ) (c : ℕ → ℕ) :
    PairLite.Oriented.axis b d (fun x q => ∑ j ∈ range n, g j x q * c j) p =
    ∑ j ∈ range n, PairLite.Oriented.axis b d (g j) p * c j := by
  have e (i : ℕ) :
      PairLite.Oriented.turn b d (fun x q => ∑ j ∈ range n, g j x q * c j) i p =
      ∑ j ∈ range n, PairLite.Oriented.turn b d (g j) i p * c j := by
    by_cases h : i ≤ FastRows.cap b <;> cases d <;> simp [PairLite.Oriented.turn,h]
  simp only [PairLite.Oriented.axis,Nat.add_eq,e,add_mul,sum_add_distrib]

theorem inner_sum (b : ℕ) (d : Masks.Mask) (z w : ℕ) (p : Bool) (n : ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) (c : ℕ → ℕ) :
    PairLite.Oriented.inner b d (fun x y z w => ∑ j ∈ range n, f j x y z w * c j) z w p =
    ∑ j ∈ range n, PairLite.Oriented.inner b d (f j) z w p * c j := by
  have e (x y : ℕ) (q : Bool) :
      (if q then 0 else ∑ j ∈ range n, f j x y z w*c j) =
      ∑ j ∈ range n, (if q then 0 else f j x y z w)*c j := by cases q <;> simp
  simp only [PairLite.Oriented.inner,PairLite.Oriented.square,e]
  have h (x : ℕ) (q : Bool) := axis_sum b (d 1) q n
    (fun j y r => if r then 0 else f j x y z w) c
  have a (x : ℕ) : PairLite.Oriented.axis b (d 1)
      (fun y r => ∑ j ∈ range n, (if r then 0 else f j x y z w) * c j) =
      fun q => ∑ j ∈ range n, PairLite.Oriented.axis b (d 1)
        (fun y r => if r then 0 else f j x y z w) q * c j := funext (h x)
  simp only [a]
  exact axis_sum b (d 0) p n
    (fun j x => PairLite.Oriented.axis b (d 1) (fun y r => if r then 0 else f j x y z w)) c

def raw (u b : ℕ) (m : Masks.Mask) (t j x y z w : ℕ) : ℕ :=
  PairLite.Oriented.cost u b (2^496) m x y z w *
    (PairLite.center b (2^496) x y z w ^ (t-j) * left u b (2^496) x y z w ^ j)

theorem mix_expand (u b : ℕ) (m : Masks.Mask) (t B : ℕ) :
    PairLite.Oriented.mixed u b m t B =
    fun x y z w => ∑ j ∈ range (t+1), raw u b m t j x y z w * (t.choose j * B^j) := by
  funext x y z w
  simp only [PairLite.Oriented.mixed,Nat.add_eq,Nat.mul_eq,Nat.pow_eq,raw]
  split
  · rename_i h; simp [h]
  rw [add_comm,add_pow,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow,show PairLite.Oriented.left u b (2^496) x y z w = left u b (2^496) x y z w by rfl]
  simp only [Nat.cast_id]
  ring

def coeff (u b : ℕ) (m d : Masks.Mask) (t z w : ℕ) (p : Bool) (j : ℕ) :=
  PairLite.Oriented.inner b d (raw u b m t j) z w p * t.choose j

theorem mix_poly (u b : ℕ) (m d : Masks.Mask) (t z w B : ℕ) (p : Bool) :
    PairLite.Oriented.inner b d (PairLite.Oriented.mixed u b m t B) z w p =
    poly (t+1) B (coeff u b m d t z w p) := by
  rw [mix_expand,inner_sum]
  simp only [poly,coeff,mul_assoc]

#print axioms mix_poly
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Suffix

-- Uniform2754OrderedGapMagnitude
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Suffix
open Contacts Paths Finset _root_.Alias29
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 14000
set_option exponentiation.threshold 600

private theorem cnt_max (b x y z w : ℕ) : FastRows.cnt b x y z w ≤ 16777216 := by
  unfold FastRows.cnt
  split
  · decide
  exact Nat.le_of_lt (Nat.mod_lt _ (by decide : 0 < FastRows.R))

private theorem limit (b : ℕ) : FastRows.radix b ≤ 2048 := (limits b).2

private theorem gate {a c : ℕ} (p : Prop) [Decidable p] (e : a ≤ c) :
    (if p then a else 0) ≤ c := by split; exact e; exact Nat.zero_le _

variable (u b x y z w : ℕ)

private theorem center_le :
    PairLite.center b (2^496) x y z w ≤ 2^526 := by
  apply le_trans (b:=8*16777216 + 4*16777216 + 2*16777216 + 1*16777216 + 1*16777216*2^496)
  · simp only [PairLite.center]
    exact
      (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add (gate _ (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _))) (gate _ (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _)))) (gate _ (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _)))) (gate _ (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _)))) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _))))
  decide

private theorem offer0_le :
    PairLite.offer0 b false (2^496) x y z w ≤ 2^526 := by
  apply le_trans (b:=16*2048 + (32*16777216 + (8*16777216 + (4*16777216 + (2*16777216 + (2*16777216*2^496 + (0)))))))
  · simp only [PairLite.offer0,Bool.false_eq_true,if_false]
    exact
      (Nat.add_le_add (gate _ (Nat.mul_le_mul_left _ (limit b)))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _))
      (Nat.add_le_add (gate _ (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _)))
      (Nat.add_le_add (gate _ (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _)))
      (Nat.add_le_add (gate _ (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _)))
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _))) le_rfl))))))
  decide

private theorem offer1_le :
    PairLite.offer1 b false (2^496) x y z w ≤ 2^526 := by
  apply le_trans (b:=16*2048 + (32*16777216 + (8*16777216 + (4*16777216 + (4*16777216*2^496 + (0))))))
  · simp only [PairLite.offer1,Bool.false_eq_true,if_false]
    exact
      (Nat.add_le_add (gate _ (Nat.mul_le_mul_left _ (limit b)))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _))
      (Nat.add_le_add (gate _ (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _)))
      (Nat.add_le_add (gate _ (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _)))
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _))) le_rfl)))))
  decide

private theorem offer2_le :
    PairLite.offer2 b false (2^496) x y z w ≤ 2^526 := by
  apply le_trans (b:=16*2048 + (32*16777216 + (8*16777216 + (8*16777216*2^496 + (0)))))
  · simp only [PairLite.offer2,Bool.false_eq_true,if_false]
    exact
      (Nat.add_le_add (gate _ (Nat.mul_le_mul_left _ (limit b)))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _))
      (Nat.add_le_add (gate _ (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _)))
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _))) le_rfl))))
  decide

private theorem offer3_le :
    PairLite.offer3 b false (2^496) x y z w ≤ 2^526 := by
  apply le_trans (b:=16*2048 + (32*16777216 + (16*16777216*2^496 + (0))))
  · simp only [PairLite.offer3,Bool.false_eq_true,if_false]
    exact
      (Nat.add_le_add (gate _ (Nat.mul_le_mul_left _ (limit b)))
      (Nat.add_le_add (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _))
      (Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (cnt_max b _ _ _ _))) le_rfl)))
  decide

private theorem left_le : PairLite.Oriented.left u b (2^496) x y z w ≤ 2^527 := by
  have e (d : Bool) (v : ℕ) : PairLite.factorAt d v ≤ v := by
    cases d <;> simp [PairLite.factorAt]
  unfold PairLite.Oriented.left
  exact Nat.add_le_add ((e _ _).trans (offer0_le b x y z w))
    ((e _ _).trans (offer1_le b x y z w))

private theorem reserve_le (d lo : Bool) (v : ℕ) (hv : v ≤ 2^526) :
    PairLite.reserve d lo b v ≤ 2 * (2^528)^(if d then 2 else 0) := by
  cases d
  · exact le_rfl
  cases lo
  · exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left 128 (limit b))
      (Nat.add_le_add (Nat.mul_le_mul_left 16 (limit b)) hv)) (by decide)
  exact Nat.zero_le _

variable (m d : Masks.Mask)
private theorem fee_le :
    PairLite.Oriented.fee u b (2^496) m x y z w ≤
      16 * (2^528)^(PairLite.Oriented.roles m) := by
  unfold PairLite.Oriented.fee
  refine le_trans (Nat.mul_le_mul (reserve_le b (m 0) _ _ (offer0_le b x y z w))
    (Nat.mul_le_mul (reserve_le b (m 1) _ _ (offer1_le b x y z w))
    (Nat.mul_le_mul (reserve_le b (m 2) _ _ (offer2_le b 0 0 z w))
      (reserve_le b (m 3) _ _ (offer3_le b 0 0 z w))))) ?_
  simp only [PairLite.Oriented.roles,PairLite.roleCount,if_true,Bool.false_eq_true,if_false,pow_add]
  exact le_of_eq (by ring)

def budget (m : Masks.Mask) (t : ℕ) := 65536*16*(2^528)^(t+PairLite.Oriented.roles m)

theorem mixed_le (t : ℕ) :
    PairLite.Oriented.mixed u b m t 1 x y z w ≤ budget m t := by
  have hm : FastEnd.fastMass b x y z w ≤ 65536 :=
    Nat.le_of_lt (Nat.mod_lt _ (by decide))
  have v : PairLite.Oriented.cost u b (2^496) m x y z w ≤
      65536 * (16 * (2^528)^(PairLite.Oriented.roles m)) := by
    simp only [PairLite.Oriented.cost,Nat.mul_eq]
    split
    · exact Nat.zero_le _
    exact Nat.mul_le_mul hm (fee_le u b x y z w m)
  simp only [PairLite.Oriented.mixed,Nat.mul_eq,Nat.add_eq,Nat.pow_eq,one_mul]
  split
  · exact Nat.zero_le _
  have e : PairLite.center b (2^496) x y z w +
      PairLite.Oriented.left u b (2^496) x y z w ≤ 2^528 :=
    le_trans (Nat.add_le_add (center_le b x y z w) (left_le u b x y z w)) (by decide)
  refine le_trans (Nat.mul_le_mul v (Nat.pow_le_pow_left e t)) ?_
  rw [budget,pow_add]
  exact le_of_eq (by ring)

#print axioms mixed_le
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Suffix

-- Uniform2754OrderedGapReadMoment
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Suffix
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 14500
set_option exponentiation.threshold 550

private theorem axis_le (b : ℕ) (d p : Bool) (g : ℕ → Bool → ℕ) (v : ℕ)
    (h : ∀ x q, g x q ≤ v) : PairLite.Oriented.axis b d g p ≤ 10*v := by
  have e (i : ℕ) : PairLite.Oriented.turn b d g i p ≤ v := by
    unfold PairLite.Oriented.turn
    split
    · exact h _ _
    split
    · exact Nat.zero_le _
    exact h _ _
  unfold PairLite.Oriented.axis
  simp only [Nat.add_eq]
  have := e 0;have := e 1;have := e 2;have := e 3;have := e 4
  have := e 5;have := e 6;have := e 7;have := e 8;have := e 9
  omega

variable (u b : ℕ) (m d : Masks.Mask) (z w : ℕ) (p : Bool)

theorem digit_guard (t : ℕ) :
    poly (t+1) 1 (coeff u b m d t z w p) < 2^PairLite.Oriented.width m t := by
  rw [←mix_poly]
  apply lt_of_le_of_lt (b:=10*(10*budget m t))
  · unfold PairLite.Oriented.inner PairLite.Oriented.square
    refine axis_le _ _ _ _ _ fun x q => axis_le _ _ _ _ _ fun y r => ?_
    change (if r then 0 else PairLite.Oriented.mixed u b m t 1 x y z w) ≤ budget m t
    split
    · exact Nat.zero_le _
    exact mixed_le u b x y z w m t
  rw [budget,PairLite.Oriented.width,pow_add 2,pow_mul 2]
  let V := (2^528)^(t+PairLite.Oriented.roles m)
  change 10 * (10 * (65536 * 16 * V)) < V * 2^28
  rw [←mul_assoc,←mul_assoc,←mul_assoc,mul_comm V]
  exact Nat.mul_lt_mul_of_pos_right (by decide) (by unfold V; positivity)

theorem digit_eq (v bits j : ℕ) :
    PairLite.Oriented.digit v bits j = unpack (2^bits) v j := by
  change (v >>> (bits*j)) &&& ((1 <<< bits)-1) = _
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    pow_mul]
  exact PairedMatrix.field_eq _ _ _

private theorem choose_eq (t j : ℕ) : PairLite.choose t j = t.choose j := by
  have f (a : ℕ) : PairLite.fac a = a.factorial := by
    induction a with
    | zero => rfl
    | succ i ih => rw [PairLite.fac,ih,Nat.factorial_succ]
  rw [PairLite.choose,RapidRank.fallLite,f,Nat.choose_eq_descFactorial_div_factorial]

theorem read_eq (k l : ℕ) :
    PairLite.Oriented.read u b m d k l z w p =
      PairLite.Oriented.inner b d (raw u b m (k+l) l) z w p := by
  have e (i : ℕ) : Nat.shiftLeft 1 i = 2^i := by
    change (1 <<< i : ℕ) = _
    rw [Nat.shiftLeft_eq,one_mul]
  have hl : l ≤ k+l := by omega
  simp only [PairLite.Oriented.read,PairLite.Oriented.diagonal,digit_eq,e,mix_poly,choose_eq]
  rw [polyExtract (digit_guard u b m d z w p (k+l)) (Nat.lt_succ_of_le hl)]
  exact Nat.mul_div_cancel _ (Nat.choose_pos hl)
#print axioms read_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Suffix

-- Uniform2754OrderedGapPointEq
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Suffix
open Contacts Paths Finset Batch Prefix.Mixed _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
set_option exponentiation.threshold 540
variable (u b : ℕ) (m d : Masks.Mask) (k x y : ℕ)

theorem raw_eq (l : ℕ) :
    raw u b m (k+l) l = PairLite.Oriented.row u b (2^496) m k 0 l := by
  funext i j z w
  have zero (v t : ℕ) : (if v=0 then 0 else v*t)=v*t := by
    split
    · subst v;exact (zero_mul _).symm
    rfl
  have base (c : ℕ) : PairLite.Oriented.centers k 0 c = c^k := by
    change c^k * 1 = _
    rw [mul_one]
  simp only [raw,PairLite.Oriented.row,base,Nat.mul_eq,Nat.pow_eq,Nat.add_sub_cancel,zero]
  rfl

theorem point_eq (p : Bool) :
    PairLite.Oriented.point u b m d k x y p =
      PairLite.Oriented.cell u b (2^496) m d k 0 x y p := by
  simp only [PairLite.Oriented.point,PairLite.Oriented.cell,PairLite.Oriented.sweep,read_eq,raw_eq]

variable (i out hit : Bool)
theorem channel_eq :
    PairLite.Oriented.channel u b k x y i out hit = portCode u b k i (out,hit) x y (2^496) := by
  have h (p : Bool) : PairLite.Oriented.half u b k x y i out hit p =
      PairLite.Oriented.part u b x y k 0 i out hit p := by
    simp only [PairLite.Oriented.half,PairLite.Oriented.part,point_eq]
  rw [PairLite.Oriented.channel,h,h]
  change PairLite.Oriented.direct u b x y k 0 i out hit = _
  rw [←direct_eq,←bank_eq]
  simp only [stripe,zero_add,Finset.sum_range_one,add_zero,pow_zero,mul_one,
    signed_port,Int.toNat_natCast]

theorem full_eq (n s : ℕ) (lim : k+x+y ≤ 24) (l : k+x+y ≤ n) (hs : s ≤ n) :
    flow u b n k i (out,hit) s x y =
    (PairLite.Oriented.full u b k x y i out hit s:ℚ) / denominator b (k+x+y) := by
  unfold PairLite.Oriented.full
  split
  · rename_i e
    rw [digit_eq,channel_eq,single_read _ _ _ _ _ _ _ _ _ l e lim,signed_port,Int.toNat_natCast]
  · rename_i e
    rw [flow_vanish _ _ _ _ _ _ _ _ _ (by omega) hs,Nat.cast_zero,zero_div]
theorem kernel_bound (u b n k : ℕ) (i out hit : Bool) (s : ℕ)
    {p t r : ℕ} (pop : k+p+t ≤ n) (hs : s ≤ n) (lim : k+p+t ≤ 24)
    (guard : Forward.folded (fun x y => (PairLite.Oriented.full u b k x y i out hit s : ℤ))
      p t * 2^61 ≤ r * 32^p * 16^t * denominator b (k+p+t)) :
    fullKernel u b n k i (out,hit) s p t ≤
      _root_.Uniform2754.Small.Packed.Columns.Directed.raw p t r := by
  have pos : 0 < radix b := (limits b).1
  unfold fullKernel
  refine Forward.normalized (by unfold denominator;positivity) ?_ guard
  intro j hj
  rw [full_eq _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) hs,Int.toNat_natCast,
    show k+j+(p-j+t)=k+p+t by omega]
#print axioms kernel_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Suffix
