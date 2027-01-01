import Uniform2752LargeFirstReadRootChoices
import Mathlib.Data.Finset.Max

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

variable {X I : Type} [DecidableEq I]

theorem newest_first (date : I → ℕ) (inj : Function.Injective date) (S : Finset I) :
    ∃ is : List I, is.Nodup ∧ is.toFinset = S ∧ is.Pairwise (fun i k => date k < date i) := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | h
    · exact ⟨[],by simp⟩
    obtain ⟨i,hi,top⟩ := S.exists_max_image date h
    obtain ⟨is,nd,eq,sorted⟩ := ih (S.erase i) (erase_ssubset hi)
    refine ⟨i :: is,List.nodup_cons.mpr ⟨?_,nd⟩,?_,List.pairwise_cons.mpr ⟨?_,sorted⟩⟩
    · intro mem
      exact notMem_erase _ _ (eq ▸ List.mem_toFinset.mpr mem)
    · rw [List.toFinset_cons,eq,insert_erase hi]
    · intro k hk
      have mem := List.mem_toFinset.mpr hk
      rw [eq] at mem
      obtain ⟨ne,hk⟩ := mem_erase.mp mem
      exact lt_of_le_of_ne (top k hk) (fun e => ne (inj e))

variable [DecidableEq X]

theorem compatible_of_dates (E : X → X → Prop) (s : I → Finset X) (date : I → ℕ)
    (is : List I) (sorted : is.Pairwise (fun i k => date k < date i))
    (apart : ∀ i k, date k < date i → Disjoint (s k) (s i))
    (later : ∀ i k, ∀ x ∈ s i, ∀ y ∈ s k, E x y → date i < date k) :
    compatible E s is := by
  induction is with
  | nil => trivial
  | cons i is ih =>
    obtain ⟨top,rest⟩ := List.pairwise_cons.mp sorted
    rw [compatible]
    refine ⟨disjoint_left.mpr ?_,?_,ih rest⟩
    · intro x hx hy
      obtain ⟨k,hk,mem⟩ := mem_biUnion.mp hx
      exact disjoint_left.mp (apart i k (top k (List.mem_toFinset.mp hk))) mem hy
    · intro x hx y hy edge
      rcases mem_union.mp hy with old|same
      · obtain ⟨k,hk,mem⟩ := mem_biUnion.mp old
        exact (top k (List.mem_toFinset.mp hk)).asymm (later i k x hx y mem edge)
      exact lt_irrefl _ (later i i x hx y same edge)

#print axioms newest_first
#print axioms compatible_of_dates
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Donor
