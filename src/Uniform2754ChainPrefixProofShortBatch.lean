import Uniform2754ChainPrefixProofShortGather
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
def batchTerm (d e : Masks.Mask) (flag neg : Bool) :=
  if flagWord d = flag ∧ fitWord c e then jointWord b c p R T L neg d (clipWord c e) else 0

theorem batchExact (d : Mask) (i flag neg : Bool) (hb : 2≤b.val) :
    (∑ k ∈ range (L+1), (if byFlag i d = flag ∧ fits c d then signedTerm b c u k p (needMask i d) R d neg else 0) * T^k) =
    batchTerm b c p R T L (masksEquiv (needMask i d)) (masksEquiv d) flag neg := by
  have fix : clipWord c (masksEquiv d) = masksEquiv (fixedMask c d) := by
    funext j;simp [clipWord,masksEquiv,fixedMask]
  have ff : flagWord (masksEquiv (needMask i d)) = byFlag i d := by
    rw [Bool.eq_iff_iff]
    simp [byFlag,flagWord,masksEquiv,←Finset.nonempty_iff_ne_empty,Finset.Nonempty,
      Fin.exists_fin_succ,or_assoc]
  have hit : fitWord c (masksEquiv d) = true ↔ fits c d := by
    simp [fitWord,masksEquiv,fits,Fin.forall_fin_succ,or_iff_not_imp_left,and_assoc]
  simp only [batchTerm,ff,hit,fix]
  by_cases h : byFlag i d = flag ∧ fits c d
  · simp only [if_pos h]
    exact jointWordEq b c u p _ R T L d neg hb (scope c d i h.2)
  simp [h]

def batchSum (i flag neg : Bool) :=
  trio (fun a x r => batchTerm b c p R T L ![i,a,x,r] ![a,x,r,false] flag neg)

theorem sumBatch (i flag neg : Bool) (hb : 2≤b.val) (hc : c<4) :
    poly (L+1) T (fun k => unsigned b c u k i p flag neg R) = batchSum b c p R T L i flag neg := by
  let F (m d : Mask) := batchTerm b c p R T L (masksEquiv m) (masksEquiv d) flag neg
  simp only [poly,unfoldSide,sum_mul]
  rw [sum_comm]
  trans ∑ d : Mask, if pending d = false then F (needMask i d) d else 0
  · apply sum_congr rfl
    intro d _
    by_cases e : pending d = false
    · rw [if_pos e]; exact batchExact b c u p R T L d i flag neg hb
    have h : ¬ fits c d := by
      intro v
      have h3 : (3 : Fin 4) ∈ d := by simpa [pending] using e
      have := v _ h3
      change 3 < c at this
      omega
    simp [e,h]
  rw [splitPending]
  simp only [F,batchSum,fromBits,Equiv.apply_symm_apply]

#print axioms sumBatch
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

