import RetainPackedRank2752
import RetainPackedBridge2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
open Contacts Paths Finset _root_.Alias29 _root_.Alias29.Radix RapidRank
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

theorem directCode_bits (u b k : ℕ) (n : Bool → ℕ) (v : Bool) (R : ℕ)
    (a c : Masks.Mask) :
    RetainPacked2752.directCode u b k n v R a c =
      natCode u b k n (fromBits a) v (fromBits c) R := by
  have h (m d : Mask) :
      RetainPacked2752.directCode u b k n v R (masksEquiv m) (masksEquiv d) =
        natCode u b k n m v d R := by
    rw [RetainPacked2752.directCode, freeAtEq]
    split
    · rename_i z
      have y : freeCode u b k n m v R = 0 := by
        rw [freeCode, powerCenter u b k, ← mul_assoc, ← freeCode, z, zero_mul]
      have p := single_le_sum (f := fun w => natCode u b k n m v w R)
        (fun _ _ => Nat.zero_le _) (mem_univ d)
      rw [natTotal, y] at p
      exact (Nat.eq_zero_of_le_zero p).symm
    · simp only [natCode, rankEvalEq, calcSumEq]
  simpa only [fromBits, Equiv.apply_symm_apply] using h (fromBits a) (fromBits c)

private theorem tag_mul (t j x : ℕ) :
    RetainPacked2752.takeTag t j x = x * (if t=j then 1 else 0) := by
  by_cases h : t = j <;> simp [RetainPacked2752.takeTag, h]

theorem directQuote_eq (u b k : ℕ) (n : Bool → ℕ) (R : ℕ)
    (i seen a c r out : Bool) (tag : Fin 4) :
    RetainPacked2752.directQuote u b k n R i seen a c r out tag.val =
      if paid seen (fromBits ![a,c,r,out]) then
        portion (fromBits ![i,a,c,r])
          (natCode u b k n (fromBits ![i,a,c,r]) false (fromBits ![a,c,r,out]) R)
          (natCode u b k n (fromBits ![i,a,c,r]) true (fromBits ![a,c,r,out]) R)
          (fun v => if v=tag.val then 1 else 0)
      else 0 := by
  have y (p q s t : Bool) : (fromBits ![p,q,s,t]).Nonempty ↔ (p || q || s || t)=true := by
    simp [fromBits,masksEquiv,Finset.Nonempty,Fin.exists_fin_succ,or_assoc]
  have z : paid seen (fromBits ![a,c,r,out]) = (seen || a || c || r || out) := by
    simp [paid,y,Bool.or_assoc]
  have f (p q s t : Bool) : (fun j : Fin 4 =>
      if j.val=0 then p else if j.val=1 then q else if j.val=2 then s else t) =
      (![p,q,s,t]:Masks.Mask) := by funext j;fin_cases j <;> rfl
  simp only [RetainPacked2752.directQuote, z, f, tag_mul, directCode_bits, portion, y]

theorem directMatrix_eq (u b k e l : ℕ) (i j h : Bool) (t : Fin 4) :
    RetainPacked2752.directMatrix u b k e l i j h t =
      modeEval u b k (lanes e l) i j h t (2^512) := by
  let F := fun m d => if paid j d then
    portion m (natCode u b k (lanes e l) m false d (2^512))
      (natCode u b k (lanes e l) m true d (2^512)) (fun v => if v=t.val then 1 else 0)
    else 0
  have eq : modeEval u b k (lanes e l) i j h t (2^512) =
      ∑ w : Mask, if pending w=h then F (needMask i w) w else 0 := by
    simp only [modeEval,F,ite_and]
  rw [eq,splitPending]
  simp only [RetainPacked2752.directMatrix, directQuote_eq, trio, F]
  <;> rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Duty.Numeric
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
open Finset Contacts Cover Batch Paths Paired
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.Duty.LatePair.Joint (gridUnit)
open Paired.Duty.Numeric Paired.RapidRank
open Bands.Cohorts.ChainRim.Adjusted.Tight
open Forward RoundedRates RoundedRates.Direct RoundedRates.Direct.Inverse
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000
set_option exponentiation.threshold 65536

theorem directLane_eq (u b k e l : ℕ) (i j h : Bool) (t : Fin 4)
    (hb : b ≤ 7) (hp : k+e+l ≤ 28) (hn : e+l ≤ 8) :
    RetainPacked2752.directLane u b k e l i j h t =
      quickLane u b k e l i j h t 1363 := by
  have p (x : ℕ) (hx : x ≤ 28-e-l) :=
    kindLimit u b x e l hb (by omega) hn i j h t
  have room : (2^512 : ℕ)^(28-e-l+e+l+1) ≤ 2^14848 := by
    rw [show 28-e-l+e+l+1=29 by omega,←pow_mul]
  simp only [RetainPacked2752.directLane, packedWiden, directMatrix_eq, quickLane, natRead]
  rw [←matrixShare, modeMatrixRead _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by decide) room p]
  simp only [modeEval,natCongr (RapidRank.chosen u b)]
  <;> rfl

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius.Reuse.Later.Walk2752.Source2752
