import Uniform2754ChainPrefixProofShortGather
import Alias29ContactsPairGatherRead
import Uniform2754ChainRepairGapClipGrow
import Uniform2754ChainPrefixProofShortRead
import Uniform2754ChainPrefixProofShortBook
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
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

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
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

open _root_.Alias29.Radix

variable (e l : ℕ) (i flag : Bool)
def baseAt := batchSum b c (fun j => if j then l else e) 1 1 L i flag neg + 1

def storage :=
  let X := baseAt b c L neg e l i flag
  batchSum b c (fun j => if j then l else e) X (X^(L+e+l+1)) L i flag neg

def readShort (s : ℕ) :=
  let X := baseAt b c L neg e l i flag
  unpack X (unpack (X^(L+e+l+1)) (storage b c L neg e l i flag) k) s

theorem jointRead (hb : 2≤b.val) (hc : c<4) (hk : k≤L)
    (s : ℕ) (hs : s ≤ L+e+l) :
    readShort b c k L neg e l i flag s = digit (pair b c k e l i flag) neg s := by
  let X := baseAt b c L neg e l i flag
  let p : Bool → ℕ := fun j => if j then l else e
  let A := fun j => unsigned b c 0 j i p flag neg
  have h (j : ℕ) (hj : j ≤ L) : A j 1 < X := by
    unfold X baseAt
    rw [←sumBatch b c 0 p 1 1 L i flag neg hb hc]
    simp only [poly,one_pow,mul_one,Nat.lt_succ_iff]
    exact single_le_sum (f:=fun a => A a 1) (fun _ _ => Nat.zero_le _) (mem_range.mpr (by omega))
  have hp (j : ℕ) (hj : j≤L) : PackedTo (L+e+l) (A j) := by
    apply (unsignedDegree b c 0 j i p flag neg).weaken
    simp only [populationSize,p,Bool.false_eq_true,↓reduceIte];omega
  have bound (j : ℕ) (hj : j<L+1) : A j X < X^(L+e+l+1) :=
    packLimit X (hp j (by omega)) (h j (by omega))
  have hX : 0 < X := Nat.succ_pos _
  have ex : unpack (X^(L+e+l+1)) (storage b c L neg e l i flag) k = A k X := by
    unfold storage
    dsimp only
    rw [←sumBatch b c 0 p X (X^(L+e+l+1)) L i flag neg hb hc]
    exact extract _ (by positivity) _ _ bound k (by omega)
  have eq : A k = pair b c k e l i flag neg := by
    funext x
    exact sumBits b c 0 k p x i flag neg hb hc
  unfold readShort
  dsimp only
  rw [ex]
  have high : A k 1 < size (pair b c k e l i flag) := by
    rw [eq];unfold size;cases neg <;> omega
  rw [rebase X _ (hp k hk) (h k hk) high s hs,eq]
  rfl

end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
