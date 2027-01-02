import Alias29ContactsPairTapeCols
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000
section
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite.Tape _root_.Alias29.Radix
open scoped Classical
variable {H T : Type} [Fintype H] [DecidableEq H] [Fintype T] (ρ : H → Bool → ℕ)
theorem pointCross (s x y N : ℕ) (w a : T → ℕ) (p : ∀ j,a j≤N)
    (b : countPoint ρ 1 1 * (∑ j,w j)<2^s) :
    PairLite.Tape.field s (countPoint ρ ((2^s)^x) ((2^s)^y) *
      pack (2^s) w (fun j => N-a j)) N =
      ∑ j,unpack (1+countPoint ρ 1 1) (countPoint ρ ((1+countPoint ρ 1 1)^x)
        ((1+countPoint ρ 1 1)^y)) (a j) * w j := by
  have h := packPoint ρ 1 0 0
  simp only [pack,one_pow,mul_one] at h
  have r : countPoint ρ 1 1 < 1+countPoint ρ 1 1 := by omega
  rw [PairLite.Tape.field,Nat.shiftRight_eq_div_pow,pow_mul 2 s N,packedWeight,←packPoint]
  rw [cross _ N _ _ _ _ p (by rwa [h])]
  simp only [pointCoeff _ _ _ _ r]

variable (n D s h : ℕ) (L : ℕ → ℕ → ℕ) (U : ℕ → ℕ)
def simplePoint (x y : ℕ) (d : ℕ) := unpack (1+countPoint ρ 1 1)
  (countPoint ρ ((1+countPoint ρ 1 1)^x) ((1+countPoint ρ 1 1)^y)) d

theorem pointLeft (b : countPoint ρ 1 1 * lowCol D 0 h n L < 2^s) :
    PairLite.Tape.field s (countPoint ρ ((2^s)^(D+1)) ((2^s)^D) * lowCol D s h n L) (D*D-1) =
    ∑ d ∈ range (n+1), (if d<D then (∑ e ∈ range (d+1), simplePoint ρ (D+1) D (D*d+e) * L d e)*h^(n-d)
        else 0) := by
  rw [lowSum] at b
  rw [lowerPack,pointCross _ _ _ _ _ _ _ (locBound n D) b,Fintype.sum_sigma,←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro d _
  by_cases hd : d.val<D
  · simp only [PairLite.Tape.lower,PairLite.Tape.loc,if_pos hd,simplePoint,
      ←Fin.sum_univ_eq_sum_range,sum_mul,mul_assoc]
  simp only [PairLite.Tape.lower,if_neg hd,mul_zero,sum_const_zero]

theorem pointRight (b : countPoint ρ 1 1 * highCol D 0 h n U < 2^s) :
    (if highCol D 0 h n U=0 then 0 else
      PairLite.Tape.field s (countPoint ρ (2^s) (2^s) * highCol D s h n U) n) =
    ∑ d ∈ range (n+1), (if d<D then 0 else simplePoint ρ 1 1 d * U d*h^(n-d)) := by
  rw [highSum] at b
  have t := pointCross ρ s 1 1 n (PairLite.Tape.upper n D h U) Fin.val (by intro j;omega) b
  simp only [pow_one] at t
  rw [highSum,upperPack,t,←Fin.sum_univ_eq_sum_range]
  split
  · rename_i z
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)] at z
    symm
    apply sum_eq_zero
    intro j hj
    have := z j hj
    unfold PairLite.Tape.upper at this
    split_ifs at this ⊢ <;> simp_all only [mul_assoc,mul_zero]
  apply sum_congr rfl
  intro j _
  unfold simplePoint PairLite.Tape.upper
  split <;> simp [mul_assoc]
#print axioms pointLeft
#print axioms pointRight
end

open Contacts Paths Finset _root_.Alias29 _root_.Alias29.PairLite _root_.Alias29.Radix
open scoped Classical
theorem composeEq {H : Type} [Fintype H] [DecidableEq H] (ρ : H → Bool → ℕ)
    (u b n D y z : ℕ) (L : ℕ → ℕ → ℕ) (U : ℕ → ℕ)
    (e : Tape.localMass u b n y z=countPoint ρ) :
    Tape.compose u b D n y z L U =
      let C := 1+countPoint ρ 1 1
      Tape.bottom (Tape.den u b) (fun d => if d<D then
        FastRows.acc (fun e => (countPoint ρ (C^(D+1)) (C^D) / C^(D*d+e) % C)*L d e) (d+1)
        else (countPoint ρ C C / C^d % C)*U d) n := by
  simp only [Tape.compose,e]
  split
  · rename_i p
    let s := Tape.width b n
    let h := Tape.den u b
    change countPoint ρ 1 1 * (1+Tape.lowCol D 0 h n L+Tape.highCol D 0 h n U) < 2^s at p
    have x : countPoint ρ 1 1 * Tape.lowCol D 0 h n L < 2^s :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) p
    have r : countPoint ρ 1 1 * Tape.highCol D 0 h n U < 2^s :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (by omega)) p
    rw [pointLeft _ _ _ _ _ _ x,pointRight _ _ _ _ _ _ r]
    simp only [Tape.bottom,seriesAcc,packedWeight,simplePoint,pow_one,←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro d hd
    split <;> simp [h]
  exact rfl

theorem bundleEq (A : Lookup) (B : Tape.Rates) (u b q D f : ℕ) (v : Window)
    (hv : validState v q) (p : promote v=v) :
    Tape.bundle A u b q D B f v.k (classCode v.x v.tx) (classCode v.y v.ty) (classCode v.z v.tz) =
    Tape.price A u b q D B f v.k (classCode v.x v.tx) (classCode v.y v.ty) (classCode v.z v.tz) := by
  have x := keyTag hv.1 (congrArg Window.tx p)
  have m := (massEq u b q v hv p).trans (funext fun E => funext fun L => (supplyPoint v u b q E L).symm)
  simp only [Tape.bundle,Tape.price,x.1]
  rw [composeEq _ _ _ _ _ _ _ _ _ m,m]
#print axioms bundleEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
