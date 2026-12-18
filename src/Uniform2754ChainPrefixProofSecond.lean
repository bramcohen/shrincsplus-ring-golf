import Uniform2754ChainPrefixProofQuick
import Alias29ContactsPairGatherRead
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


open _root_.Alias29.CDF
variable (b : Fin 11) (c u k : ℕ) (p : Bool → ℕ) (m : Mask) (t : Quad) (R : ℕ)

open _root_.Alias29 RapidRank
variable (T L : ℕ) (d : Mask) (neg : Bool)





theorem shortElim (hc : c≤1) (hp : p true≠0) (i a : Bool) (e : Masks.Mask) (s : Quad) :
    colSum b c p R T L neg ![i,a,false,false] e s = 0 := by
  have per : perBand b c (clipped b c s) R true = 0 := by
    have x : ¬(2 : Fin 4).val ≤ c := by change ¬2≤c;omega
    have y : ¬(3 : Fin 4).val ≤ c := by change ¬3≤c;omega
    simp only [perBand,if_true,shortOff,if_neg x,if_neg y,zero_add]
  have z : (0:ℕ)^p true = 0 := zero_pow hp
  simp [colSum,costAt,manual,roleCount,per,z]

def secondSum (i a : Bool) :=
  (FastRows.total (fun x => FastRows.total (fun y =>
    marg2 b.val x y * seenCol b 1 p R T L neg ![i,a,false,false] ![a,false,false,false] x y 0 0) 10) 10).toNat

theorem secondBatch (i flag : Bool) :
    fastBatch b 1 p R T L neg i flag =
      (if flag then secondSum b p R T L neg i true else 0) +
      (if i=flag then secondSum b p R T L neg i false else 0) := by
  simp [fastBatch,trio,flagWord,fitWord,shortTotal,secondSum]

theorem secondSkip (i flag : Bool) (hp : p true≠0) :
    fastBatch b 1 p R T L neg i flag = 0 := by
  have z (n : ℕ) : FastRows.total (fun _ => 0) n = 0 := by
    induction n <;> simp_all only [FastRows.total,add_zero]
  simp [secondBatch,secondSum,seenCol,shortElim b 1 p R T L neg (by decide) hp,z]

#print axioms secondSkip
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

