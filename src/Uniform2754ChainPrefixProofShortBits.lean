import Uniform2754ChainPrefixProofShortExact
import Alias29ContactsPairRankBits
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

def fitWord (c : ℕ) (d : Masks.Mask) : Bool :=
  (!d 0 || decide (0<c)) && (!d 1 || decide (1<c)) &&
  (!d 2 || decide (2<c)) && (!d 3 || decide (3<c))

def clipWord (c : ℕ) (d : Masks.Mask) : Masks.Mask :=
  fun i => decide (c ≤ i.val) || d i

def flagWord (d : Masks.Mask) : Bool := d 0 || d 1 || d 2 || d 3

def wordTerm (d e : Masks.Mask) (flag neg : Bool) :=
  if flagWord d = flag ∧ fitWord c e then wholeCost b c k p R d (clipWord c e) neg else 0

theorem wordExact (d : Mask) (i flag neg : Bool) (hb : 2≤b.val) :
    (if byFlag i d = flag ∧ fits c d then signedTerm b c u k p (needMask i d) R d neg else 0) =
    wordTerm b c k p R (masksEquiv (needMask i d)) (masksEquiv d) flag neg := by
  have fix : clipWord c (masksEquiv d) = masksEquiv (fixedMask c d) := by
    funext j;simp [clipWord,masksEquiv,fixedMask]
  have ff : flagWord (masksEquiv (needMask i d)) = byFlag i d := by
    rw [Bool.eq_iff_iff]
    simp [byFlag,flagWord,masksEquiv,←Finset.nonempty_iff_ne_empty,Finset.Nonempty,
      Fin.exists_fin_succ,or_assoc]
  have hit : fitWord c (masksEquiv d) = true ↔ fits c d := by
    simp [fitWord,masksEquiv,fits,Fin.forall_fin_succ,or_iff_not_imp_left,and_assoc]
  simp only [wordTerm,ff,hit,fix]
  split
  · rename_i h
    exact manualPrice b c u k p _ R d neg hb (scope c d i h.2)
  rfl

def bitsSum (i flag neg : Bool) :=
  trio (fun a x r => wordTerm b c k p R ![i,a,x,r] ![a,x,r,false] flag neg)

theorem sumBits (i flag neg : Bool) (hb : 2≤b.val) (hc : c<4) :
    unsigned b c u k i p flag neg R = bitsSum b c k p R i flag neg := by
  let F (m d : Mask) := wordTerm b c k p R (masksEquiv m) (masksEquiv d) flag neg
  rw [unfoldSide]
  trans ∑ d : Mask, if pending d = false then F (needMask i d) d else 0
  · apply sum_congr rfl
    intro d _
    by_cases e : pending d = false
    · rw [if_pos e]; exact wordExact b c u k p R d i flag neg hb
    have h : ¬ fits c d := by
      intro v
      have h3 : (3 : Fin 4) ∈ d := by simpa [pending] using e
      have := v _ h3
      change 3 < c at this
      omega
    simp [e,h]
  rw [splitPending]
  simp only [F,bitsSum,fromBits,Equiv.apply_symm_apply]

#print axioms sumBits
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
