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




def headValue (i : Bool) (x : ℕ) :=
  seenCol b 0 p R T L false ![i,false,false,false] ![false,false,false,false] x 0 0 0

theorem headSign (i : Bool) (x : ℕ) (h : neg = true ∨ p true ≠ 0) :
    seenCol b 0 p R T L neg ![i,false,false,false] ![false,false,false,false] x 0 0 0 = 0 := by
  let s : Quad := ![x,0,0,0]
  let e : Masks.Mask := ![false,false,false,false]
  have sig : signProduct (clipWord 0 e) (markSlot b.val s) = if x ≤ cap b.val then 1 else 0 := by
    by_cases a : x ≤ cap b.val <;> simp [s,e,signProduct,signAxis,markSlot,clipWord,a]
  change colSum _ _ _ _ _ _ _ _ (clipWord 0 e) s = 0
  unfold colSum costAt
  rw [sig]
  rcases h with hn|hp
  · subst neg
    split <;> simp [sideWeight]
  have per : perBand b 0 (clipped b 0 s) R true = 0 := by
    simp [perBand,shortOff]
  have z : (0:ℕ)^p true = 0 := zero_pow hp
  simp [manual,roleCount,per,z]

theorem headBatch (i flag : Bool) :
    fastBatch b 0 p R T L neg i flag =
    if i=flag ∧ neg=false ∧ p true=0 then
      (FastRows.total (fun x => marg1 b.val x * headValue b p R T L i x) 10).toNat else 0 := by
  have step : fastBatch b 0 p R T L neg i flag =
      if i=flag then
      (FastRows.total (fun x => marg1 b.val x *
        seenCol b 0 p R T L neg ![i,false,false,false] ![false,false,false,false] x 0 0 0) 10).toNat
      else 0 := by
    simp [fastBatch,trio,flagWord,fitWord,shortTotal]
  rw [step]
  by_cases h : neg=false ∧ p true=0
  · rw [h.1]
    simp [h.2,headValue]
  have v : neg=true ∨ p true≠0 := by cases neg <;> simp_all
  have z (n : ℕ) : FastRows.total (fun _ => 0) n = 0 := by
    induction n <;> simp_all only [FastRows.total,add_zero]
  simp [h,headSign b p R T L neg i _ v,z]

#print axioms headBatch
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

