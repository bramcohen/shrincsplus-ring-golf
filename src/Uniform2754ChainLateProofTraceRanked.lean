import Uniform2754ChainLateProofTraceEligible
import Uniform2754ChainLateProofTraceBudget

/-! For fixed paths retain one copy of each mask and charge pair.
This removes rank words before summing over the choices of service. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
open Alive.RankMask
variable {n j : ℕ}

abbrev Item (n : ℕ) := (ℕ → Finset (Fin n)) × ℚ

def rankPrice (j : ℕ) (A : ℕ → Finset (Fin n)) :=
  ∏ b : Fin 11, Alive.RankMask.price (digitTest b.val) (helperMask A b) (requiredDates A j b) (lastDateMask j b)

theorem unionPrice {f : Ranks (Fin n) → ℚ} (hj : j < 44) (items : Finset (Item n))
    (nn : ∀ e ∈ items, 0 ≤ e.2)
    (paid : ∀ u, 0 < f u → ∃ e ∈ items, checks e.1 j u ∧ f u ≤ e.2) :
    avg f ≤ ∑ e ∈ items, e.2 * rankPrice j e.1 := by
  let g := fun (e : Item n) u => e.2 * Masks.ind (checks e.1 j u)
  have positive (u) (e) (h : e ∈ items) : 0 ≤ g e u := by
    unfold g Masks.ind
    split
    · simpa using nn e h
    · simp
  refine le_trans (b:=avg (fun u => ∑ e ∈ items, g e u)) ?_ ?_
  · apply avgMono
    intro u
    by_cases pos : 0 < f u
    · obtain ⟨e,mem,ok,le⟩ := paid u pos
      refine le_trans ?_ (single_le_sum (positive u) mem)
      simpa only [g,Masks.ind,if_pos ok,mul_one] using le
    exact (le_of_not_gt pos).trans (sum_nonneg (positive u))
  rw [average_sum items g]
  apply sum_le_sum
  intro e _
  unfold g rankPrice
  rw [avgTimes,←checksPrice e.1 hj]
  exact le_rfl

variable (k : Fin 3) (p : Profile) (x : Ticket) (y : Bucket n) (z : Trace n j)

def charge (u : Ranks (Fin n)) := terminalCharge k (rerank k x u.2) (rerankBucket k y u) p z

def label (u : Ranks (Fin n)) : Item n :=
  let v := rerank k x u.2
  let b := rerankBucket k y u
  if h : ∃ s, realizes k v b p z s then
    (eligibility k v b h.choose_spec.2.2.choose,charge k p x y z u)
  else (fun _ => ∅,0)

@[irreducible] def labels : Finset (Item n) :=
  univ.image (label k p x y z)

theorem label_ok (u : Ranks (Fin n)) (pos : 0 < charge k p x y z u) :
    checks (label k p x y z u).1 j u ∧ charge k p x y z u = (label k p x y z u).2 := by
  have h : ∃ s, realizes k (rerank k x u.2) (rerankBucket k y u) p z s := by
    by_contra no
    rw [charge,terminalCharge,dif_neg no] at pos
    exact lt_irrefl _ pos
  have test := eligibility_checks h.choose_spec.2.2.choose_spec.1
  have back : oldRanks k (rerank k x u.2) (rerankBucket k y u) = u :=
    congrArg (fun w : Samples n => w.2.2) (exchangeTwice k (x,y,u))
  rw [back] at test
  simp only [label,dif_pos h]
  exact ⟨test,trivial⟩

def cost := ∑ e ∈ labels k p x y z, e.2 * rankPrice j e.1

theorem cost_bound (hj : j < 44) : avg (charge k p x y z) ≤ cost k p x y z := by
  apply unionPrice hj
  · intro e he
    unfold labels at he
    obtain ⟨u,_,rfl⟩ := mem_image.mp he
    simp only [label]
    split
    · exact terminalNN _ _ _ _ _
    · exact le_rfl
  · intro u pos
    have h := label_ok k p x y z u pos
    refine ⟨label k p x y z u,?_,h.1,h.2.le⟩
    unfold labels
    exact mem_image_of_mem _ (mem_univ _)

theorem budget (hn : 0 < n) (hj : j < 44) (hp : p ∈ grid n) :
    mass (book k hn hj) p ≤ Load.unitCap k *
      ∑ z : Trace n j, avg (fun x => avg (fun y => cost k p x y z)) := by
  rw [book_sum k hn hj hp]
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  apply sum_le_sum
  intro z _
  unfold traceWeight
  rw [averageRanks k (fun x y => terminalCharge k x y p z)]
  exact avgMono fun x => avgMono fun y => cost_bound k p x y z hj

#print axioms budget
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
