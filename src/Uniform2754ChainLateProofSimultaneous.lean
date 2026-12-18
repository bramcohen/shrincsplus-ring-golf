import Uniform2754ChainLateProofRowUnion
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def rerankBucket (k : Fin 3) (y : Bucket n) (z : Ranks (Fin n)) : Bucket n :=
  fun l => rerank k (y l) (fun b => z.1 b l)

def coveredRanks (k : Fin 3) (x : Ticket) (y : Bucket n) (j : ℕ) (r : Fin n → ℕ)
    (M : Fin 11 → Finset Mask) (z : Ranks (Fin n)) :=
  ∃ a : Schedule n j, respects k (rerank k x z.2) (rerankBucket k y z) r a ∧
    ∀ b : Fin 11, 4*b.val ≤ j → doubles a b ∈ M b

def rankCost (j : ℕ) (q : Fin 11 → Fin n → Choice) (M : Fin 11 → Finset Mask) :=
  ∏ b : Fin 11, if 4*b.val ≤ j then
    ∑ m ∈ M b, Single.digitCost b (j-4*b.val) m (q b) else 1

theorem simultaneous (k : Fin 3) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ) (hj : j < 44)
    (off : ∀ i, r i < j+1 → ¬together k x (y i) (r i)) :
    ∃ q : Fin 11 → Fin n → Choice, (∀ b i, ((q b i).run).valid) ∧
    (∀ b : Fin 11, ∀ i : Fin 4, 4*b.val+i.val ≤ j → ∀ l,
      cutEvent k x (y l) (r l) (4*b.val+i.val) = (q b l).run.atSlot i.val) ∧
    ∀ M, avg (fun z => Masks.ind (coveredRanks k x y j r M z)) ≤ rankCost j q M := by
  choose v hv eq using fun (b : Fin 11) l => shapeAt k x (y l) (4*b.val) (r l) j (off l)
  let q := fun b l => Choice.plain (v b l)
  refine ⟨q,hv,fun b i h l => eq b l i.val i.isLt h,fun M => ?_⟩
  apply allRows
  intro z hz b hb
  obtain ⟨a,valid,mem⟩ := hz
  refine ⟨doubles a b,mem b hb,?_⟩
  intro i hi
  have hit := maskHit valid b hb i hi
  refine Iff.trans (rowHit k b (q b) (z.1 b,z.2 b) (rerank k x z.2)
    (rerankBucket k y z) r i (rerankDigit k x z.2 b i)
    (fun l => rerankDigit k (y l) (fun d => z.1 d l) b i) ?_).symm hit
  intro l
  unfold rerankBucket
  rw [rerankEvent _ _ _ _ _ _ _ (by omega)]
  exact eq b l i.val i.isLt (by omega)

#print axioms simultaneous
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
