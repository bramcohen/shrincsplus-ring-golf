import Uniform2754ChainPrefixProofShortBatch
import Uniform2754ChainPrefixProofShortRead
import Uniform2754ChainPrefixProofShortBook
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

#print axioms jointRead
end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix

