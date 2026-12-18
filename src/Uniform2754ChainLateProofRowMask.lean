import Uniform2754ChainLateProofMenuCell
import Uniform2754ChainRepairGapSignedCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open Reentry.Paired Reentry.Paired.Forest Paths

def doubles (a : Schedule n j) (b : Fin 11) : Mask :=
  univ.filter fun i : Fin 4 => ∃ h : 4*b.val+i.val < j, ∃ p, a ⟨_,h⟩ = .inr p

def localHit (k : Fin 3) (x : Ticket) (y : Bucket n) (r : Fin n → ℕ) (t : ℕ) :=
  ∃ i, t < r i ∧ provides k x (y i) t

theorem maskHit {a : Schedule n j} {y : Bucket n} {r : Fin n → ℕ}
    (m : respects k x y r a) (b : Fin 11) (hb : 4*b.val ≤ j) (i : Fin 4)
    (hi : i.val ≤ j-4*b.val) :
    localHit k x y r (4*b.val+i.val) ↔ i.val < j-4*b.val ∧ i ∉ doubles a b := by
  have ne : localHit k x y r (4*b.val+i.val) ↔ ¬maskedOut k x y r (4*b.val+i.val) := by
    unfold localHit maskedOut
    simp
  rw [ne]
  by_cases h : 4*b.val+i.val < j
  · have eq := m.2 ⟨_,h⟩
    change (maskedOut k x y r (4*b.val+i.val) ↔ ∃ p, a ⟨_,h⟩ = .inr p) at eq
    rw [eq]
    simp only [doubles,mem_filter,mem_univ,true_and]
    exact ⟨fun miss => ⟨by omega,fun ⟨_,p,e⟩ => miss ⟨p,e⟩⟩,
      fun z ⟨p,e⟩ => z.2 ⟨h,p,e⟩⟩
  · rw [show 4*b.val+i.val = j by omega]
    simp [m.1,show ¬ i.val < j-4*b.val by omega]

theorem maskAverage (k : Fin 3) (b : Fin 11) (hb : 4*b.val ≤ j)
    (a : Schedule n j) (r : Fin n → ℕ) (q : Fin n → Choice)
    (X : Row (Fin n) b → Ticket) (Y : Row (Fin n) b → Bucket n)
    (matchHit : ∀ z, ∀ i : Fin 4, i.val ≤ j-4*b.val →
      (localHit k (X z) (Y z) r (4*b.val+i.val) ↔ hitAt b q z i)) :
    avg (fun z => Masks.ind (respects k (X z) (Y z) r a)) ≤
      Single.digitCost b (j-4*b.val) (doubles a b) q := by
  rw [← Single.averageTest]
  apply avgMono
  intro z
  have imp (m : respects k (X z) (Y z) r a) :
      ShortMask b (j-4*b.val) (doubles a b) q z :=
    fun i hi => (matchHit z i hi).symm.trans (maskHit m b hb i hi)
  unfold Masks.ind
  by_cases h : respects k (X z) (Y z) r a
  · rw [if_pos h, if_pos (imp h)]
  · rw [if_neg h]
    split <;> norm_num

#print axioms maskHit
#print axioms maskAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
