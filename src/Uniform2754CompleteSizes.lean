import Uniform2754ChainPhysicalInvoiceSplit
import Uniform2754OutsideTripleMajorGate
import Uniform2754OutsideTripleShare
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option Elab.async false

namespace Sizes

/-- Assign exactly one cell to each complete residual event. The last
cell receives every cover of size at least eleven. -/
def remaining (j : ℕ) : Occurrence := fun k n a r =>
  minor j k n a r ∨ long j k n a r

variable {n j : ℕ} {k : Fin 3} {a : Bucket n} {r : Ticket}

theorem existsSize (hj : interior j) (h : remaining j k n a r) :
    ∃ m, 4 ≤ m ∧ m ≤ n+2 ∧ shape j m k n a r := by
  rcases h with h|h
  · obtain ⟨m,hm,h',hs⟩ := minorWitness h
    exact ⟨m,hm,by omega,hs⟩
  obtain ⟨_,m,hm,h',hs⟩ := longWitness hj h
  exact ⟨m,by omega,h',hs⟩

def assigned (j : ℕ) (k : Fin 3) (a : Bucket n) (r : Ticket) : Fin 8 :=
  if h : interior j ∧ remaining j k n a r then
    ⟨min (Nat.find (existsSize h.1 h.2) - 4) 7,by omega⟩
  else 0

def group (j : ℕ) (m : Fin 8) : Occurrence := fun k n a r =>
  remaining j k n a r ∧ assigned j k a r = m

theorem selected {m : Fin 8} (hj : interior j) (h : group j m k n a r) :
    ∃ b, shape j b k n a r ∧ 4 ≤ b ∧ b ≤ n+2 ∧ min b 11 = m.val+4 := by
  obtain ⟨h,rfl⟩ := h
  have witness := existsSize hj h
  obtain ⟨lo,hi,p⟩ := Nat.find_spec witness
  refine ⟨_,p,lo,hi,?_⟩
  rw [assigned,dif_pos ⟨hj,h⟩]
  change min (Nat.find witness) 11 = min (Nat.find witness-4) 7 + 4
  omega

theorem longFloor {m : Fin 8} (hj : interior j) (h : group j m k n a r)
    (hl : m.val = 7) : 10 ≤ n := by
  obtain ⟨h,e⟩ := h
  have u := existsSize hj h
  rw [assigned,dif_pos ⟨hj,h⟩] at e
  have v := congrArg Fin.val e
  change min (Nat.find u - 4) 7 = m.val at v
  rcases h with h|h
  · obtain ⟨b,l,t,s⟩ := minorWitness h
    have w := Nat.find_min' u (show 4 ≤ b ∧ b ≤ n+2 ∧ shape j b k n a r from
      ⟨l,by omega,s⟩)
    omega
  exact (longWitness hj h).1

def possible (j n : ℕ) (k : Fin 3) (m : Fin 8) :=
  Major.threshold k.val j ≤ n ∧ m.val + 4 ≤ n+2 ∧
    if m.val = 7 then 10 ≤ n else m.val+4 < n ∧ 8 ≤ k.val+j+(m.val+4)

theorem supported {m : Fin 8} (hj : interior j) (high : n ≤ 28)
    (h : group j m k n a r) : possible j n k m := by
  obtain ⟨b,p,l,u,eq⟩ := selected hj h
  refine ⟨Major.necessary p.1.1 high,by omega,?_⟩
  split
  · next hm => exact longFloor hj h hm
  · have b10 : b ≤ 10 := by omega
    have lt := Major.strictShape p b10 (hj.2.trans (by decide)) high
    have age := shapeAge p
    omega

theorem absent {m : Fin 8} (hj : interior j) (high : n ≤ 28)
    (bad : ¬ possible j n k m) : occurrenceCost (group j m) k n = 0 := by
  have no (a : Bucket n) (r : Ticket) : ¬group j m k n a r :=
    fun h => bad (supported hj high h)
  simp [occurrenceCost,Masks.ind,no,avgConst]

theorem bounded {m : Fin 8} (hj : interior j) (hm : m.val < 7) :
    occurrenceCost (group j m) k n ≤ occurrenceCost (shape j (m.val+4)) k n := by
  unfold occurrenceCost
  refine avgMono fun a => mul_le_mul_of_nonneg_left (avgMono fun r => ?_) (Load.capPos k)
  by_cases p : group j m k n a r
  · obtain ⟨b,e,_,_,eq⟩ := selected hj p
    have t : b = m.val+4 := by omega
    subst b
    simp [Masks.ind,p,e]
  simp only [Masks.ind,if_neg p]
  split <;> norm_num

theorem one (j : ℕ) (k : Fin 3) (a : Bucket n) (r : Ticket) :
    Masks.ind (minor j k n a r) + Masks.ind (long j k n a r) =
      ∑ m : Fin 8,Masks.ind (group j m k n a r) := by
  rw [sum_eq_single_of_mem (assigned j k a r) (mem_univ _) (by
    intro m _ ne
    simp [Masks.ind,group,Ne.symm ne])]
  by_cases h : minor j k n a r
  · have no : ¬long j k n a r := fun g => g.2 h.1
    simp [Masks.ind,h,no,group,remaining]
  simp [Masks.ind,h,group,remaining]

theorem all (j n : ℕ) (k : Fin 3) :
    occurrenceCost (minor j) k n + occurrenceCost (long j) k n =
      ∑ m : Fin 8, occurrenceCost (group j m) k n := by
  unfold occurrenceCost
  rw [←avgPlus,←Partial.sumAvg8]
  apply congrArg avg
  funext b
  rw [←mul_add,←mul_sum,←avgPlus,←Partial.sumAvg8]
  simp_rw [one]

#print axioms all
#print axioms absent
#print axioms bounded
end Sizes
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical
