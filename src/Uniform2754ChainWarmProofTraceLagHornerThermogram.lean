import Uniform2754ChainWarmProofTraceSleepInt
import Uniform2754ChainWarmProofTraceLagHornerPanelProof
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

namespace Forward.RoundedRates.Send
namespace Sleep

namespace PackedRates
open _root_.Uniform2754.Small.Packed (limb polynomial_limb)
open WarmCore.Intake.Light.Lag.Horner.Panel (slots total_slots packed_slots read_slot)
open WarmCore.Token (accumulate)

def firstPoly (c : ℕ) := slots (fun i => initial c (28-i)) 29

def linear (v : ℕ) := (2048:ℕ[X])+Polynomial.C v*Polynomial.X

def agrees (P : ℕ[X]) (f : ℕ → ℕ) (n : ℕ) :=
  ∀ j : ℕ, j+n ≤ 28 → P.coeff (28-j) = f j

theorem agreeOne {P : ℕ[X]} {f : ℕ → ℕ} {n : ℕ} (h : agrees P f n) (v : ℕ) :
    agrees (linear v*P) (step v f) (n+1) := by
  intro j hj
  rw [linear,add_mul,coeff_add,show (2048:ℕ[X])=((2048:ℕ):ℕ[X]) by norm_num,
    coeff_natCast_mul,mul_assoc,coeff_C_mul,show 28-j=28-(j+1)+1 by omega,coeff_X_mul]
  rw [h (j+1) (by omega),show 28-(j+1)+1=28-j by omega,h j (by omega)]
  norm_num [step]

theorem agreeMany {P : ℕ[X]} {f : ℕ → ℕ} {n : ℕ} (h : agrees P f n) (v a : ℕ) :
    agrees ((linear v)^a*P) (advance v f a) (n+a) := by
  induction a with
  | zero => simpa [advance] using h
  | succ a ih =>
    rw [pow_succ',mul_assoc,advance,Nat.add_succ]
    exact agreeOne ih v

def body (l m t c : ℕ) := (linear 8)^t*((linear 4)^m*((linear 1)^l*firstPoly c))

theorem agree (l m t c : ℕ) : agrees (body l m t c) (readings l m t c) (l+m+t) := by
  have f : agrees (firstPoly c) (initial c) 0 := by
    intro j h
    rw [firstPoly,read_slot _ (by omega),show 28-(28-j)=j by omega]
  simpa only [Nat.zero_add,body,readings] using agreeMany (agreeMany (agreeMany f 1 l) 4 m) 8 t

def fits (c : ℕ) :=
  2056^28 * accumulate (fun i => initial c (28-i)) 29 < 2^4096

theorem fitBody (l m t c : ℕ) (h : l+m+t ≤ 28) (hf : fits c) :
    (body l m t c).eval 1 < 2^4096 := by
  apply lt_of_le_of_lt _ hf
  simp only [body,linear,eval_mul,eval_pow,eval_add,eval_C,eval_X,firstPoly,total_slots,
    mul_one,←mul_assoc]
  norm_num
  apply Nat.mul_le_mul_right
  have e := pow_le_pow_right₀ (by decide : (1:ℕ) ≤ 2056) (show t+m+l≤28 by omega)
  rw [pow_add,pow_add] at e
  exact le_trans (Nat.mul_le_mul (Nat.mul_le_mul le_rfl
    (Nat.pow_le_pow_left (by decide : 2052 ≤ 2056) m))
    (Nat.pow_le_pow_left (by decide : 2049 ≤ 2056) l)) e

def baseWord (c : ℕ) := WarmCore.Intake.Light.Lag.Horner.Panel.pack 4096
  (fun i => initial c (28-i)) 29

def combine (l m t P : ℕ) :=
  (2048+(8 <<< 4096))^t*((2048+(4 <<< 4096))^m*((2048+(1 <<< 4096))^l*P))

def extract (W j : ℕ) := (W >>> (4096*(28-j))) % (1 <<< 4096)

theorem realization (l m t c : ℕ) :
    (body l m t c).eval (2^4096) = combine l m t (baseWord c) := by
  have lin (v : ℕ) : (linear v).eval (2^4096) = 2048+(v <<< 4096) := by
    rw [linear,eval_add,eval_mul,eval_C,eval_X,Nat.shiftLeft_eq]
    congr 1
    norm_num
  rw [body,eval_mul,eval_pow,lin,eval_mul,eval_pow,lin,eval_mul,eval_pow,lin,firstPoly,packed_slots]
  rfl

theorem exactRead (l m t c j : ℕ) (h : j+(l+m+t) ≤ 28) (hf : fits c) :
    extract (combine l m t (baseWord c)) j = readings l m t c j := by
  rw [extract,←realization,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,one_mul,pow_mul]
  exact (polynomial_limb _ _ (fitBody l m t c (by omega) hf) _).trans
    (agree l m t c j h)

#print axioms exactRead

theorem exactRounded (q l m t c j : ℕ) (h : j+(l+m+t) ≤ 28) (hf : fits c) :
    rounded q l m t c j =
    extract (combine l m t (baseWord c)) j * 2048^(q-(l+m+t)) := by
  rw [rounded,tabulateEq,exactRead _ _ _ _ _ h hf]
  rfl

#print axioms exactRounded
