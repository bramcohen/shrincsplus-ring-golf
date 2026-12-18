import Uniform2754ChainRepairGapPairsJoin
import Uniform2754ChainRepairGapTwoSlots
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Grouped
open GapEdges
variable {j : ℕ} {I J : Type} [DecidableEq J]
    {S : Finset I} {L : I → Instance n j} {H : Finset J}
    {v : J → Fin n → ℚ} {m : J → ℚ} {link : I → J}

theorem reuseZero (B : Spot → ℚ) {f : ℕ → ℚ} (z : ∀ j,f j=0)
    (l : List Spot) (k : ℕ) : SheetMass.reuse B f l k=0 := by
  induction l generalizing k with
  | nil => exact z k
  | cons i l ih => rw [SheetMass.reuse,ih,ih,mul_zero,add_zero]

def deposits (a : Shape) (R : ℕ) (V : Finset Spot → ℚ) (k : ℕ) :=
  ∑ s∈(smallSets a R).filter (fun s => s.card=k),V s

def matchedPrice (a : Shape) (M : ℕ → ℚ) (B : ℕ → Spot → ℚ) (k : ℕ) :=
  ∑ w∈matchesFor a,SheetMass.reuse (B k) (pairRate a w k M) (GapEdges.survivors a.marks w) k

def carried (a : Shape) (M : ℕ → ℚ) :=
  ∑ w∈matchesFor a,pairRate a w 0 M 0 * penalty a

theorem regroup (a : Shape) (M : ℕ → ℚ) (R : ℕ) (B : ℕ → Spot → ℚ)
    (V : Finset Spot → ℚ) (p : ℚ) (n : ℕ) (z : ∀ k,n < k → M k=0)
    (hg : 0 < a.g) (lg : 4*(R:ℤ) ≤ a.g*size a.h) :
    sharpPrice a M R B V p =
      (∑ k∈Icc 2 n,matchedPrice a M B k * deposits a R V k) + carried a M * p := by
  unfold sharpPrice pairPrice
  rw [sum_add_distrib,carried,sum_mul]
  congr 1
  · rw [sum_comm]
    let D := smallSets a R
    let T := D.filter (fun s => s.card ≤ n)
    have map : ∀ s∈T,s.card∈Icc 2 n := by
      intro s h
      obtain ⟨m,le⟩ := mem_filter.mp h
      obtain ⟨ys,hb⟩ := mem_filter.mp m
      exact mem_Icc.mpr ⟨Forest.needsTwo hg lg (mem_powerset.mp ys) hb.1,le⟩
    rw [←sum_subset (filter_subset (fun s : Finset Spot => s.card ≤ n) D) ?_,←sum_fiberwise_of_maps_to map]
    · refine sum_congr rfl fun k hk => ?_
      have eq : T.filter (fun s => s.card=k)=D.filter (fun s => s.card=k) := by
        ext s
        have := (mem_Icc.mp hk).2
        simp only [T,mem_filter]
        constructor
        · exact fun m => ⟨m.1.1,m.2⟩
        exact fun m => ⟨⟨m.1,by rw [m.2];exact this⟩,m.2⟩
      rw [eq,deposits,mul_sum]
      refine sum_congr rfl fun s hs => ?_
      rw [(mem_filter.mp hs).2,matchedPrice,sum_mul]
    intro s hs ht
    have gt : n < s.card := lt_of_not_ge (fun x => ht (mem_filter.mpr ⟨hs,x⟩))
    refine sum_eq_zero fun w _ => ?_
    rw [reuseZero _ (fun j => ?_),zero_mul]
    unfold pairRate
    split
    · rw [z _ (by omega),mul_zero]
    rw [mul_zero]
  exact sum_congr rfl fun w _ => (mul_assoc ..).symm
#print axioms regroup
end Grouped
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

