import Uniform2754CompleteRun
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

namespace Auxiliary
variable {H : Ticket → Prop} {t d : ℕ}

variable {U : Fin n → Finset Ticket} {i : Fin n}

/-- Sum over a fixed label last, while leaving every other ticket
unchanged. The base slice uses any one admissible reference value. -/
private theorem slice (c : Ticket) (hc : c ∈ U i) (F : Bucket n → ℚ) :
    (∑ a ∈ Fintype.piFinset U, F a) =
      ∑ a ∈ (Fintype.piFinset U).filter (fun a => a i = c),
        ∑ y ∈ U i, F (Function.update a i y) := by
  have put (a : Bucket n) (ha : a ∈ Fintype.piFinset U) (y : Ticket) (hy : y ∈ U i) :
      Function.update a i y ∈ Fintype.piFinset U := by
    apply Fintype.mem_piFinset.mpr
    intro b
    by_cases e : b = i
    · subst b
      simpa only [Function.update_self] using hy
    rw [Function.update_of_ne e]
    exact Fintype.mem_piFinset.mp ha b
  have twice (a : Bucket n) (y : Ticket) :
      Function.update (Function.update a i y) i (a i) = a := by
    funext b
    by_cases e : b = i
    · subst b
      simp
    rw [Function.update_of_ne e,Function.update_of_ne e]
  rw [← sum_product']
  refine sum_bij' (fun a _ => (Function.update a i c,a i))
    (fun z _ => Function.update z.1 i z.2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact mem_product.mpr ⟨mem_filter.mpr ⟨put a ha c hc,Function.update_self ..⟩,
      Fintype.mem_piFinset.mp ha i⟩
  · intro z hz
    obtain ⟨a,b⟩ := mem_product.mp hz
    exact put _ (mem_filter.mp a).1 _ b
  · exact fun a _ => twice a c
  · intro z hz
    have eq := (mem_filter.mp (mem_product.mp hz).1).2
    exact Prod.ext (eq ▸ twice z.1 z.2) (Function.update_self ..)
  exact fun a _ => congrArg F (twice a c).symm

def insertPair (i : Fin n) (a : Bucket n) (z : Ticket × Ticket) :=
  (Function.update a i z.1, z.2)

/-- Apply the forced exchange within a population. One coordinate
carries the marked prefix and the new ticket is unrestricted. -/
theorem batchRun {u l : ℕ} (lo : j+1+l ≤ d) (hi : d < 46)
    (sel : U i = batchOf H) (stable : Exposed k d H) (x : Ticket) (out : Bool)
    (F : Bucket n × Ticket → ℚ) :
    (∑ a ∈ Fintype.piFinset U, ∑ v : Ticket,
      F (insertPair i a (couple j d x out (a i, force j u l v)))) =
    ∑ a ∈ Fintype.piFinset U, ∑ v : Ticket, F (a,force j u l v) := by
  by_cases ne : (U i).Nonempty
  · obtain ⟨c,hc⟩ := ne
    rw [slice c hc,slice c hc (fun a => ∑ v : Ticket, F (a,force j u l v))]
    refine sum_congr rfl fun a _ => ?_
    have q := coupledRun (u:=u) lo hi stable x out (fun z => F (insertPair i a z))
    rw [pool,←sel,sum_product,sum_product] at q
    simpa only [insertPair,pin,Function.update_self,Function.update_idem] using q
  have empty : Fintype.piFinset U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    exact ne ⟨_,Fintype.mem_piFinset.mp ha i⟩
  simp only [empty,sum_empty]

#print axioms batchRun
end Auxiliary
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
