import Uniform2754ChainOrderedProofNativeByte
import Uniform2754ChainOrderedProofNativeReverse
import Uniform2754ChainOrderedProofNativeTailPay
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
open Contacts Paths Finset Batch Ending
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open _root_.Alias29.Radix
variable {n : ℕ} {p : Fin 44} {H : Caps n p} {P : Pool H}

def quickFee (C : Reverse P) (r : ℕ) (A : RateTable 28) (k d : ℕ) (o : Bool) (w : ℕ → ℕ)
    (v : Bool → ℕ → ℕ) :=
  let x := weighted d w (v false)
  if k+d≤n ∧ n≤28 ∧ x*maxWeight C (k+d) r < 2^768 then
    ((weighted d w (v true) * lead C (k+d) r) >>> (768*(k+d))) % (2^768)
  else due A k d o w v (chargePool P r o (k+d))

theorem quickFeeEq (C : Reverse P) (r : ℕ) (X : Library 28) (k d : ℕ) (i o : Bool)
    (w : ℕ → ℕ) :
    quickFee C r (X k i) k d o w (sheet X k i d o) =
      due (X k i) k d o w (sheet X k i d o) (chargePool P r o (k+d)) := by
  unfold quickFee
  dsimp only
  split
  · next h =>
    have h1 := maxWeightLE C (k+d) r h.1
    have hx := lt_of_le_of_lt (Nat.mul_le_mul_left _ h1) h.2.2
    have hy : chargePool P r o = chargePool P r false := rfl
    rw [hy,←jointFeeEq,jointFee,leadEq C _ _ h.1]
    rw [min_eq_right (by omega : k+d+1≤29),cross,if_pos hx] <;> rfl
  rfl

def reverseGrade (C : Reverse P) (r cap : ℕ) (A : RateTable 28) (k d : ℕ) (o : Bool)
    (w : ℕ → ℕ) (v : Bool → ℕ → ℕ) (J : TailTable) :=
  if k+d<cap then due A k d o w v (J o (k+d)) else quickFee C r A k d o w v

theorem reverseGradeEq (C : Reverse P) (r cap : ℕ) (X : Library 28) (k d : ℕ) (i o : Bool)
    (w : ℕ → ℕ) (J : TailTable) :
    reverseGrade C r cap (X k i) k d o w (sheet X k i d o) J =
      due (X k i) k d o w (sheet X k i d o) (Census.blend cap J (chargePool P r) o (k+d)) := by
  rw [reverseGrade,quickFeeEq]
  split
  · next h =>
    have hh : Census.blend cap J (chargePool P r) o (k+d)=J o (k+d) := by
      funext s;exact if_pos h
    rw [hh]
  · next h =>
    have hh : Census.blend cap J (chargePool P r) o (k+d)=chargePool P r o (k+d) := by
      funext s;exact if_neg h
    rw [hh]

def reverseTotal (C : Reverse P) (r cap u b c k : ℕ) (i : Bool) (L : List Packed.Pair) (J : TailTable)
    (X : Library 28) (G : Grid) :=
  if 1<c ∧ L.length≤n ∧ 0<den u b then
    ∑ d ∈ range (L.length+1),
      den u b^(n-d)*((16*radix b)^(n-(k+d)) *
        ∑ o, reverseGrade C r cap (X k i) k d o (fun e => extractFast L n (Kernel.slot n d e))
          (G k i d o) J)
  else Brief.charge u b n c k i L (Census.blend cap J (chargePool P r)) X

theorem reverseTotalEq (C : Reverse P) (r cap u b c k : ℕ) (i : Bool) (L : List Packed.Pair)
    (J : TailTable) (X : Library 28) :
    reverseTotal C r cap u b c k i L J X (sheet X) =
      spent u b n c k i L (Census.blend cap J (chargePool P r)) X (sheet X) := by
  simp only [reverseTotal,reverseGradeEq,spent,extractFastEq]

theorem zeroCap (r : ℕ) (J : TailTable) : Census.blend 0 J (chargePool P r)=chargePool P r := by
  funext o a s
  simp [Census.blend]

def reverseSheet (C : Reverse P) (d : ℕ) (b : Fin 11) (c u : ℕ) (X : Library 28) (G : Grid) : Sheet where
  kept := fun i w => reverseTotal C (w.x+w.y+w.z) d u b.val c w.k i (Packed.detail u b.val n w)
    (lookup H w) X G
  other := fun i k r => reverseTotal C r 0 u b.val c k i (Packed.pool u b.val n k r)
    (chargePool P r) X G

theorem reverseSheetEq (C : Reverse P) (d : ℕ) (b : Fin 11) (c u : ℕ) {X : Library 28} {G : Grid}
    (hc : c<4) (ok : X=sliced c) (eg : G=sheet X) :
    reverseSheet C d b c u X G=Census.selectedSheet d p b c u n := by
  rw [←longEq P d b c u hc ok eg,eg]
  simp only [reverseSheet,long,reverseTotalEq,zeroCap,pricing]

#print axioms reverseSheetEq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Memo.Contract
