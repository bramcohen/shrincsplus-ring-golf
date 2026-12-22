import Uniform2754OrderedGapOriented
import Uniform2754OrderedGapStripe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Suffix
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite.Oriented
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000
set_option maxRecDepth 13000

def polarity (b : ℕ) (d : Bool) (x : ℕ) :=
  PairLite.signAxis d (decide (x ≤ FastRows.cap b))

theorem turn_eq (b : ℕ) (d : Bool) (f : ℕ → Bool → ℕ) (i : ℕ) :
    diff (turn b d f i) = polarity b d i * diff (f i) := by
  by_cases h : i ≤ FastRows.cap b <;> cases d <;>
    simp [turn,polarity,PairLite.signAxis,h,diff]

theorem axis_eq (b : ℕ) (d : Bool) (f : ℕ → Bool → ℕ) :
    diff (axis b d f) = ∑ x ∈ range 10, polarity b d x * diff (f x) := by
  simp only [←turn_eq]
  norm_num [axis,diff,sum_range_succ,Nat.add_eq]
  ring

theorem square_eq (b : ℕ) (d e : Bool) (f : ℕ → ℕ → Bool → ℕ) :
    diff (PairLite.Oriented.square b d e f) = plane fun x y => polarity b d x * (polarity b e y * diff (f x y)) := by
  change diff (axis b d (fun x => axis b e (f x))) = _
  simp only [axis_eq,plane_eq,mul_sum]

theorem inner_eq (b : ℕ) (d : Masks.Mask) (f : ℕ → ℕ → ℕ → ℕ → ℕ) (z w : ℕ) :
    diff (PairLite.Oriented.inner b d f z w) =
      plane fun x y => polarity b (d 0) x * (polarity b (d 1) y * f x y z w) := by
  change diff (PairLite.Oriented.square b (d 0) (d 1) (fun x y q => if q then 0 else f x y z w)) = _
  rw [square_eq]
  simp only [diff,if_true,Bool.false_eq_true,if_false,Nat.cast_zero,sub_zero]

theorem sweep_eq (b : ℕ) (d : Masks.Mask) (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (g : ℕ → ℕ → ℕ) :
    diff (PairLite.Oriented.sweep b d f g) = plane fun z w =>
      (plane fun x y => PairLite.calcOrient b d x y z w * f x y z w) * g z w := by
  have scale (h : Bool → ℕ) (a : ℕ) :
      diff (fun p => Nat.mul (h p) a) = diff h * a := by
    simp [diff,Nat.mul_eq,sub_mul]
  rw [show PairLite.Oriented.sweep b d f g = PairLite.Oriented.square b (d 2) (d 3)
      (fun z w q => Nat.mul (PairLite.Oriented.inner b d f z w q) (g z w)) by rfl,square_eq]
  simp only [scale,inner_eq,plane_eq,mul_sum,sum_mul]
  refine sum_congr rfl fun z _ => sum_congr rfl fun w _ =>
    sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp only [polarity,PairLite.calcOrient]
  ring
variable (u b R : ℕ) (m d : Masks.Mask) (a L T : ℕ)
def value (l x y z w : ℕ) : ℕ :=
  let c := FastEnd.fastMass b x y z w
  if c=0 then 0 else c * fee u b R m x y z w *
    (ladder a L T (PairLite.center b R x y z w) * left u b R x y z w ^ l)

theorem fused_value (l z w : ℕ) :
    fused u b R m d a L T l z w =
      plane fun x y => PairLite.calcOrient b d x y z w * value u b R m a L T l x y z w := by
  unfold fused
  refine congrArg plane ?_
  funext x y
  have zero (r s : ℤ) : (if r=0 then 0 else r*s)=r*s := by
    split
    · subst r;simp
    rfl
  simp only [zero,charge,value]
  by_cases hc : FastEnd.fastMass b x y z w = 0
  · simp [hc]
  by_cases hd : PairLite.calcOrient b d x y z w = 0
  · simp [hd]
  simp only [if_neg hc,if_neg hd,Nat.cast_mul]
  ring

def unsigned (n : Bool → ℕ) (p : Bool) : ℕ :=
  let h := PairLite.roleCount m true
  let l := PairLite.roleCount m false
  let c := PairLite.fall (n true) h * PairLite.fall (n false) l
  if c=0 then 0 else c * PairLite.Oriented.sweep b d
    (value u b R m a L T (n false-l))
    (fun z w => right u b R z w ^ (n true-h)) p

theorem unsigned_eq (n : Bool → ℕ) :
    tile u b R m d a L T n = diff (unsigned u b R m d a L T n) := by
  rw [show unsigned u b R m d a L T n = (fun p => unsigned u b R m d a L T n p) by rfl]
  unfold tile unsigned
  dsimp only
  split
  · simp [diff]
  have scale (c : ℕ) (f : Bool → ℕ) :
      diff (fun p => c*f p) = c*diff f := by simp [diff,mul_sub]
  simp only [scale,sweep_eq,fused_value]

set_option exponentiation.threshold 12500 in
theorem powers_eq (c L : ℕ) :
    PairLite.Oriented.powers c L = PairLite.series (((2:ℕ)^496)^25*c) L := by
  induction L with
  | zero => rfl
  | succ j ih =>
    have e (v : ℕ) : Nat.add 1 (Nat.shiftLeft (Nat.mul c v) 12400) =
        1+(((2:ℕ)^496)^25*c)*v := by
      change 1+((c*v) <<< 12400) = _
      rw [Nat.shiftLeft_eq,←pow_mul,mul_comm (c*v),←mul_assoc]
    exact (congrArg (fun w => Nat.add 1 (Nat.shiftLeft (Nat.mul c w) 12400)) ih).trans
      (e (PairLite.series (((2:ℕ)^496)^25*c) j))

theorem row_eq (l : ℕ) :
    PairLite.Oriented.row u b R m a L l = value u b R m a L ((2^496)^25) l := by
  funext x y z w
  simp only [PairLite.Oriented.row,PairLite.Oriented.cost,PairLite.Oriented.centers,
    Nat.mul_eq,Nat.pow_eq,powers_eq,value,ladder]
  by_cases h : FastEnd.fastMass b x y z w=0
  · simp [h]
  simp only [if_neg h]
  split
  · rename_i e
    change FastEnd.fastMass b x y z w * fee u b R m x y z w = 0 at e
    rw [e,zero_mul]
  rfl

theorem cell_eq (x y : ℕ) :
    tile u b R m d a L ((2^496)^25) (counts x y) =
    diff (PairLite.Oriented.cell u b R m d a L x y) := by
  rw [unsigned_eq]
  apply congrArg diff
  funext p
  simp only [PairLite.Oriented.cell,unsigned,row_eq,Nat.mul_eq,Nat.pow_eq]
  rfl
#print axioms cell_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Suffix
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Suffix
open Contacts Paths Finset Batch Prefix.Mixed _root_.Alias29 _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 16000
set_option exponentiation.threshold 512

variable (u b x y a L : ℕ) (i out hit : Bool)
def sideSum (p : Bool) :=
  ∑ d : Mask, if pending d=out then
    (if decide (needMask i d).Nonempty = hit then
      (if hit then 1 else 4) * PairLite.Oriented.cell u b (2^496)
        (masksEquiv (needMask i d)) (masksEquiv d) a L x y p else 0) else 0

theorem side_eq (p : Bool) :
    sideSum u b x y a L i out hit p = PairLite.Oriented.part u b x y a L i out hit p := by
  let F := fun m d : Mask =>
    if decide m.Nonempty = hit then
      (if hit then 1 else 4) * PairLite.Oriented.cell u b (2^496)
        (masksEquiv m) (masksEquiv d) a L x y p else 0
  have z (j k l r : Bool) : PairLite.Oriented.bits j k l r = ![j,k,l,r] := by
    funext t;fin_cases t <;> rfl
  have yes (j k l r : Bool) :
      decide (fromBits ![j,k,l,r]).Nonempty = (j || k || l || r) := by
    apply Bool.eq_iff_iff.mpr
    simp [fromBits,masksEquiv,Finset.Nonempty,Fin.exists_fin_succ,or_assoc]
  unfold sideSum
  rw [splitPending i out F]
  unfold PairLite.Oriented.part
  rw [show PairLite.Oriented.eight = trio by rfl]
  apply congrArg trio
  funext j k l
  simp only [F,yes,z]
  simp only [fromBits,Equiv.apply_symm_apply]

theorem direct_eq :
    (bank u b x y a L (2^496) ((2^496)^25) i (out,hit)).toNat =
    PairLite.Oriented.direct u b x y a L i out hit := by
  have bridge : bank u b x y a L (2^496) ((2^496)^25) i (out,hit) =
      (sideSum u b x y a L i out hit false : ℤ) - sideSum u b x y a L i out hit true := by
    simp only [bank,sideSum,Nat.cast_sum,←sum_sub_distrib]
    refine sum_congr rfl fun d _ => ?_
    simp only [port,Prod.mk.injEq,cell_eq,PairLite.Oriented.diff]
    by_cases hp : pending d = out
    · by_cases hm : (needMask i d).Nonempty <;> cases hit <;> simp [hp,hm,mul_sub]
    simp [hp]
  rw [bridge,side_eq,side_eq,Int.toNat_sub]
  rfl

theorem direct_flow (n j s : ℕ) (h : a+L+x+y ≤ 24) (hj : j ≤ L)
    (l : a+j+x+y ≤ n) (hs : s ≤ a+j+x+y) :
    flow u b n (a+j) i (out,hit) s x y =
    (unpack (2^496) (unpack ((2^496)^25)
      (PairLite.Oriented.direct u b x y a L i out hit) j) s : ℚ) /
        denominator b (a+j+x+y) := by
  rw [←direct_eq]
  exact bank_flow _ _ _ _ _ _ _ _ _ _ _ h hj l hs

#print axioms direct_flow
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Suffix
