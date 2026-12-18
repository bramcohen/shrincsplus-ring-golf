import Alias29EndFull
import Uniform2754ChainOrderedProofNativePolynomial
import Uniform2754ChainOrderedProofNativeTrim
import Uniform2754ChainOrderedProofNativeTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census


open Reentry.Uniform2754.HighSource



open Reentry.Partial Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Cover
namespace Moments

theorem routeLen {h q n : ℕ} {l r : ℤ} {g : List Tile} (m : g ∈ routes h q n l r) :
    g.length=n := by
  induction n generalizing l r g with
  | zero => rw [routes] at m; split at m <;> simp_all
  | succ n ih =>
    rw [routes] at m
    obtain ⟨i,_,m⟩ := List.mem_flatMap.mp m
    split at m
    · obtain ⟨ys,hy,rfl⟩ := List.mem_map.mp m
      rw [List.length_cons,ih hy]
    simp at m

def mass (p : Fin 44) (g : List Tile) (q : ℕ) :=
  choices univ (fee p g) (fun x => if x=q then 1 else 0) 0

theorem expand (p : Fin 44) (g : List Tile) (a t : ℕ) :
    coverage p g a t = ∑ q∈range (g.length+1),mass p g q * table8 a (t+q) := by
  unfold coverage mass choices
  simp only [sum_mul,Nat.zero_add]
  rw [sum_comm (s:=range (g.length+1))]
  refine sum_congr rfl fun T hT => ?_
  have lt : T.card ∈ range (g.length+1) := by
    have h := card_le_univ T
    rw [Fintype.card_fin] at h
    exact mem_range.mpr (by omega)
  simp [mul_ite,ite_mul,lt]

def base (p : Fin 44) (a r q : ℕ) :=
  let D := (2:ℚ)^(36-(p.val+1))
  (table8 (a+1) (r+q)+(D-1)*(table8 a (r+q)+(1/2^8)*table8 a (r+1+q))) / D

theorem moved (p : Fin 44) (g : List Tile) (a r : ℕ) :
    carrierEnd p g a r = ∑ q∈range (g.length+1),mass p g q * base p a r q := by
  simp only [carrierEnd,expand,mul_sum,←sum_add_distrib,sum_div]
  refine sum_congr rfl fun q _ => ?_
  unfold base
  ring

def early (p : Fin 44) (d q : ℕ) :=
  ∑ g∈templates (span p.val) d,(d.factorial:ℚ)*generationFactor p g * mass p g q
def earlyPrice (p : Fin 44) (d a r : ℕ) :=
  ∑ q∈range (d+1), early p d q * base p a r q

theorem earlyEq (p : Fin 44) (d a r : ℕ) (lo : p.val<36) :
    coefficient p d a r = earlyPrice p d a r := by
  simp only [coefficient,if_pos lo,earlyPrice,early,sum_mul]
  rw [sum_comm (s:=range (d+1))]
  refine sum_congr rfl fun g hg => ?_
  have h : g.length=d := routeLen (List.mem_toFinset.mp hg)
  rw [moved,h,mul_sum]
  exact sum_congr rfl fun _ _ => (mul_assoc ..).symm

def first (p : Fin 44) (d : ℕ) :=
  ∑ g∈templates (span p.val) d, (d.factorial:ℚ) *
   (if p.val<40 then Fourth.Batch40.offFee p (generation g) else Reentry.Uniform2754.HighSource.sizeFactor g.length)
def second (p : Fin 44) (d : ℕ) :=
  ∑ g∈templates (span p.val) d, (d.factorial:ℚ) *
   (if p.val<40 then Fourth.Batch40.carryPrice p (generation g)
    else Reentry.Uniform2754.HighSource.sizeFactor g.length * endRate p (generation g))

def due (p : Fin 44) := if p.val<40 then Coins.Forty.due else Close.countPay
def latePrice (p : Fin 44) (d a r : ℕ) :=
    first p d * due p a r + second p d * due p (a+1) r

theorem lateEq (p : Fin 44) (d a r : ℕ) (hi : 36≤p.val) :
    coefficient p d a r = latePrice p d a r := by
  by_cases h : p.val<40 <;>
    simp only [coefficient,if_neg (show ¬p.val<36 by omega),h,if_true,if_false,
      latePrice,first,second,due,Fourth.ending,Close.ending,Fourth.carried,sum_mul,←sum_add_distrib] <;>
    (apply sum_congr rfl;intro g _;ring)
#print axioms earlyEq
#print axioms lateEq
end Moments
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census


open Reentry.Uniform2754.HighSource



open Reentry.Partial Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Cover
namespace Moments


open Polynomial

def adm (p : Fin 44) (g : List Tile) (i : Fin g.length) : ℕ :=
  2^(10-(farAge p i.val-used g i))
def twice (p : Fin 44) (g : List Tile) : ℕ :=
  (if p=35 ∧ 0<generation g then 1 else 2) * 2^(p.val+1+generation g-36)

theorem admEq (p : Fin 44) (g : List Tile) (i : Fin g.length) :
    (adm p g i:ℚ)=1024 * fee p g i := by
  have u : farAge p i.val-used g i ≤ 10 := by unfold farAge;split <;> omega
  simp only [adm,fee,Nat.cast_pow,Nat.cast_ofNat,←mul_div_assoc,mul_one]
  rw [eq_div_iff (by positivity),←pow_add,Nat.sub_add_cancel u]
  norm_num

theorem twiceEq (p : Fin 44) (g : List Tile) :
    (twice p g:ℚ) = 2 * generationFactor p g := by
  unfold twice generationFactor
  split <;> push_cast <;> ring

def codes (p : Fin 44) (d : ℕ) : ℕ[X] :=
  ∑ g∈templates (span p.val) d,
    ∑ T ∈ (univ : Finset (Fin g.length)).powerset,
      Polynomial.C (twice p g * ∏ i∈T,adm p g i) * Polynomial.X^T.card

def evaluate (p : Fin 44) (d R : ℕ) :=
  ∑ g∈templates (span p.val) d, twice p g * ∏ i, (1+adm p g i*R)

theorem evalCodes (p : Fin 44) (d R : ℕ) :
    (codes p d).eval R=evaluate p d R := by
  unfold codes evaluate
  rw [eval_finsetSum]
  refine sum_congr rfl fun g _ => ?_
  rw [eval_finsetSum,prod_one_add,mul_sum]
  refine sum_congr rfl fun T _ => ?_
  simp only [eval_mul,eval_C,eval_pow,eval_X,prod_mul_distrib,prod_const,mul_assoc]

theorem extract (p : Fin 44) (d q : ℕ) :
    (d.factorial:ℚ)*((codes p d).coeff q:ℚ) = (2*1024^q)*early p d q := by
  simp only [codes,finsetSum_coeff,coeff_C_mul_X_pow,Nat.cast_sum,early,mass,choices,mul_sum]
  refine sum_congr rfl fun g _ => sum_congr rfl fun T _ => ?_
  by_cases h : T.card=q
  · subst q
    simp only [Nat.zero_add,if_true,mul_one,Nat.cast_mul,Nat.cast_prod,twiceEq,admEq,prod_mul_distrib,prod_const]
    ring
  · simp [h,Ne.symm h]

def vector (p : Fin 44) (d q : ℕ) : ℚ :=
  let R := evaluate p d 1+1
  (d.factorial:ℚ) * (((evaluate p d R / R^q) % R:ℕ):ℚ) / (2*1024^q)

theorem vectorEq (p : Fin 44) (d q : ℕ) : vector p d q=early p d q := by
  unfold vector
  dsimp only
  rw [←evalCodes p d (evaluate p d 1+1),Packed.recover _ _ _ (by rw [evalCodes];omega)]
  rw [extract]
  field_simp
#print axioms vectorEq

open _root_.Alias29.FastEnd (book8 bookOk result8 resultEq8 previous memoB memoBOk
  tails tailFn tailPass memoSigns passSigns)
open _root_.Alias29

def final8 (a b : ℕ) := (result8 a b:ℚ) / fullDen8 a b
def final4 (a b : ℕ) := (previous 0 a b:ℚ) / (priceDen4 (a+b)*1020^5)

theorem final8Eq : final8=table8 := by
  funext a b
  rw [final8,resultEq8]
  exact end8Eq book8 bookOk a b

theorem final4Eq : final4=Coins.Forty.due := by
  funext a b
  rw [final4,previous,memoB.sound _ memoBOk,tailFn,tails.sound _ tailPass,memoSigns.sound _ passSigns]
  exact end4Eq book8 bookOk a b

def fastBase (p : Fin 44) (a r q : ℕ) :=
  let D := (2:ℚ)^(36-(p.val+1))
  (final8 (a+1) (r+q)+(D-1)*(final8 a (r+q)+(1/2^8)*final8 a (r+1+q))) / D

def fast (p : Fin 44) (d a r : ℕ) :=
  let due := if p.val<40 then final4 else Close.countPay
  if p.val<36 then ∑ q∈range (d+1), vector p d q * fastBase p a r q
  else first p d * due a r + second p d * due (a+1) r

theorem fastEq : fast=coefficient := by
  funext p d a r
  by_cases h : p.val<36
  · rw [earlyEq _ _ _ _ h]
    simp only [fast,if_pos h,fastBase,vectorEq,final8Eq,earlyPrice,base]
  rw [lateEq _ _ _ _ (by omega)]
  simp only [fast,if_neg h,final4Eq,latePrice,due]
#print axioms fastEq

end Moments
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
