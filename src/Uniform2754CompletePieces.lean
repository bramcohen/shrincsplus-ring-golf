import Uniform2754CompleteSizes
import Uniform2754HighSourceLength

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected
open Finset Contacts Batch Paths Cover
open _root_.Alias29.Digest (Ticket)
open Reentry.Uniform2754.HighSource
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000

/-- Coordinates are distinct owners and repeated owners, respectively. -/
def pieces (n : ℕ) (m : Fin 8) : Finset (ℕ × ℕ) :=
  ((range (n+1)) ×ˢ range 3).filter (fun p => min (p.1+p.2) 11 = m.val+4)

def part (j : ℕ) (p : ℕ × ℕ) : Occurrence := fun k n b x =>
  fullAt j k n b x ∧ ∃ xs,
    Complete (firstFrame k x j) (Event.tapes k b) (j+1) 11 xs ∧
    (owners xs).card = p.1 ∧ (repeatedSet xs).card = p.2

variable {n j : ℕ} {k : Fin 3} {m : Fin 8}

theorem selectPart (hj : interior j) {b : Bucket n} {x : Ticket}
    (h : Sizes.group j m k n b x) : ∃ p ∈ pieces n m, part j p k n b x := by
  obtain ⟨_,⟨full,xs,e,rfl⟩,_,_,eq⟩ := Sizes.selected hj h
  refine ⟨((owners xs).card,(repeatedSet xs).card),?_,full,xs,e,rfl,rfl⟩
  have hn := card_le_univ (owners xs)
  rw [Fintype.card_fin] at hn
  rw [Reentry.Uniform2754.HighSource.census e le_rfl] at eq
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hn),
    mem_range.mpr (Nat.lt_succ_of_le (returnCount e le_rfl))⟩,eq⟩

/-- A union bound allows independent cut choices even inside the final size bucket. -/
theorem addParts (hj : interior j) :
    occurrenceCost (Sizes.group j m) k n ≤
      ∑ p ∈ pieces n m, occurrenceCost (part j p) k n := by
  let f := fun p (b : Bucket n) (x : Ticket) => Masks.ind (part j p k n b x)
  have point (b : Bucket n) (x : Ticket) :
      Masks.ind (Sizes.group j m k n b x) ≤ ∑ p ∈ pieces n m, f p b x := by
    have nn : ∀ p ∈ pieces n m, 0 ≤ f p b x := by
      intro p _
      unfold f Masks.ind
      split <;> norm_num
    unfold Masks.ind
    split
    · rename_i h
      obtain ⟨p,hp,e⟩ := selectPart hj h
      refine le_trans ?_ (single_le_sum nn hp)
      simp [f,Masks.ind,e]
    · exact sum_nonneg nn
  let F := fun p (b : Bucket n) => Load.unitCap k * avg (f p b)
  have eq : (∑ p ∈ pieces n m, occurrenceCost (part j p) k n) =
      avg (fun b => ∑ p ∈ pieces n m, F p b) := by
    change (∑ p ∈ pieces n m, avg (F p)) = _
    unfold avg
    rw [← sum_div, sum_comm]
  rw [eq]
  apply avgMono
  intro b
  unfold F
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  have swap : (∑ p ∈ pieces n m, avg (f p b)) =
      avg (fun x => ∑ p ∈ pieces n m, f p b x) := by
    unfold avg
    rw [← sum_div, sum_comm]
  rw [swap]
  exact avgMono (point b)

#print axioms addParts
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Projected
