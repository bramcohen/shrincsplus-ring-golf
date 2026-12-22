import Uniform2754WarmReplayContract
import Uniform2754RimArithmeticDefDegree
import Uniform2754RimArithmeticDefReduced

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
open _root_.Uniform2754.WarmReplayDigit Finset Polynomial
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 4096

theorem rankRow (p : Pattern) (c f B : ℕ) :
    (∑ i ∈ range (c+f+1), ranks p c f i * (B:ℤ)^i) =
      ratio f * (32400:ℤ)^(28-c-f) * packedRanks p c f B := by
  rw [←poolPoly_eval,eval_eq_sum_range' (Nat.lt_succ_of_le (poolPoly_degree p c f words)),
    Nat.cast_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  simp only [ranks,Cap.kernel,poolPoly_coeff,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc]

theorem rankSmall (p : Pattern) (c : ℕ) (hp : p.length = 4) :
    rankMass c (ranks p c) ≤ 2^646 := by
  have tab : (List.range 29).all (fun a => (List.range (29-a)).all fun b =>
      decide (ratio b * (32400:ℤ)^(28-a-b) * 2^(Reduced.width (a+b)) ≤ 2^641)) = true := by
    decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at tab
  unfold rankMass
  apply le_trans (b := ∑ _f ∈ range (29-c), (2:ℤ)^641)
  · apply sum_le_sum
    intro f hf
    rw [mem_range] at hf
    have e := rankRow p c f 1
    simp only [Nat.cast_one,one_pow,mul_one] at e
    have pos (i : ℕ) : 0 ≤ ranks p c f i := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    simp only [abs_of_nonneg (pos _),e]
    apply le_trans _ (tab c (by omega) f hf)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (by decide) _))
    rw [←poolPoly_eval]
    exact_mod_cast (Reduced.mass_lt p (c+f) c f hp le_rfl).le
  · rw [sum_const,card_range,nsmul_eq_mul]
    have k : ((29-c : ℕ) : ℤ) ≤ 29 := by omega
    exact (mul_le_mul_of_nonneg_right k (by decide +kernel : (0:ℤ) ≤ 2^641)).trans (by decide +kernel)

def score (w c f : ℕ) : List RankAtom → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun z _ r =>
    Nat.add (Nat.mul z.2.2.2.2 (Nat.mul
      (Nat.pow (Nat.add z.1 (Nat.shiftLeft z.2.1 w)) c)
      (Nat.pow (Nat.add z.2.2.1 (Nat.shiftLeft z.2.2.2.1 w)) f))) r)

theorem score_eq (w c f : ℕ) (L : List RankAtom) :
    score w c f L = readRanks L c f (2^w) := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    rcases z with ⟨a,b,x,y,v⟩
    change v * ((a+(b <<< w))^c * (x+(y <<< w))^f) + score w c f L = _
    rw [ih]
    simp only [readRanks,List.map_cons,List.sum_cons,Nat.shiftLeft_eq,mul_assoc]

def series (w c : ℕ) (L : List RankAtom) (n : ℕ) :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun f acc =>
    Nat.add (Nat.shiftLeft (Nat.mul (Nat.mul (Nat.factorial 28 / Nat.factorial f)
      (Nat.pow 32400 (28-c-f))) (score w c f L)) (w*(29*f))) acc) n

theorem series_eq (w c : ℕ) (p : Pattern) (L : List RankAtom)
    (ok : ∀ f B, readRanks L c f B = packedRanks p c f B) (n : ℕ) :
    (series w c L n : ℤ) = ∑ f ∈ range n, ∑ i ∈ range (c+f+1),
        ranks p c f i * ((2:ℤ)^w)^(i+29*f) := by
  induction n with
  | zero => simp [series]
  | succ f ih =>
    change (↑(((Nat.factorial 28 / Nat.factorial f * 32400^(28-c-f) *
      score w c f L) <<< (w*(29*f))) + series w c L f) : ℤ) = _
    rw [Nat.cast_add,ih,sum_range_succ,add_comm,score_eq,ok,Nat.shiftLeft_eq]
    congr 1
    simp only [pow_add,←mul_assoc,←Finset.sum_mul]
    have h := rankRow p c f (2^w)
    rw [Nat.cast_pow,Nat.cast_ofNat] at h
    rw [h]
    simp only [ratio,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_mul]

theorem rankPack_eq (w c : ℕ) (p : Pattern) (L : List RankAtom)
    (ok : ∀ f B, readRanks L c f B = packedRanks p c f B) :
    rankPack (2^w) c (ranks p c) = series w c L (29-c) :=
  (series_eq w c p L ok (29-c)).symm

#print axioms rankPack_eq
#print axioms rankSmall
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.WarmContract
