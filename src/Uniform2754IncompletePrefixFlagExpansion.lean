import Uniform2754IncompletePrefixFlagInsert
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
open Finset Contacts Batch Cover Uniform2754.HighSource
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open _root_.Uniform2754.IncompleteRows
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {q t L : ℕ} {k : Fin 3} {j : Fin 44}

open OrbitLimits
namespace Stem.Layout

def flagTerm (F G : Spot → ℚ) (f : Flags → ℚ) (a : Flags) (t s : Finset Spot) :=
  (∏ z ∈ t \ s, F z) * (∏ z ∈ s, G z) * finishSet f a s

theorem flagExpansion (F G : Spot → ℚ) (f : Flags → ℚ)
    (l : List Spot) (nd : l.Nodup) (a : Flags) :
    ∑ s ∈ l.toFinset.powerset, flagTerm F G f a l.toFinset s = flagTrail F G f l a := by
  induction l generalizing a with
  | nil => simp [flagTerm,finishSet,flagTrail]
  | cons z l ih =>
    obtain ⟨nz,tail⟩ := List.nodup_cons.mp nd
    have fresh : z ∉ l.toFinset := by simpa using nz
    have out (s) (hs : s ∈ l.toFinset.powerset) : z ∉ s :=
      fun hz => fresh (mem_powerset.mp hs hz)
    rw [List.toFinset_cons,sum_powerset_insert fresh,flagTrail]
    congr 1
    · rw [←ih tail,mul_sum]
      refine sum_congr rfl fun s hs => ?_
      have eq : insert z l.toFinset \ s = insert z (l.toFinset \ s) := by
        ext u
        by_cases h : u = z
        · subst u
          simp [out s hs]
        simp [h]
      rw [flagTerm,eq,prod_insert (fun h => fresh (mem_sdiff.mp h).1),flagTerm]
      ring
    have eq (s : Finset Spot) : insert z l.toFinset \ insert z s = l.toFinset \ s := by
      ext u
      by_cases h : u = z
      · subst u
        simp [fresh]
      simp [h]
    split
    · rename_i used
      exact sum_eq_zero fun s hs => by rw [flagTerm,flagInsert f a (out s hs),if_pos used,mul_zero]
    rename_i free
    rw [←ih tail,mul_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [flagTerm,flagInsert f a (out s hs),if_neg free,eq,prod_insert (out s hs),flagTerm]
    ring

#print axioms flagExpansion
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
