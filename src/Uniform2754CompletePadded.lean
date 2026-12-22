import Uniform2754CarrierWordBound
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
namespace Coins.Account.CarrierFinite
open Colors Rolling CarrierSupply CarrierAccept PhysicalRanks Wide.Repair.Hybrid
variable {n g q f d : ℕ} {M : Policies} {z : Lanes n} {p : Census} {σ : CarrierAccept.Shape}

def padded (n : ℕ) (w : RankWord) :=
  w.1 ++ w.2 ++ List.replicate (n-(w.1.length+w.2.length)) Run.dark

def runVector (n : ℕ) (l : List Run) (i : Fin n) : Run :=
  if h : i.val < l.length then l[i.val] else .dark

theorem vector_count (l : List Run) (len : l.length = n) (r : Run) :
    Fintype.card {i // runVector n l i = r} = (l.filter fun x => x = r).length := by
  subst n
  have e : runVector l.length l = l.get := by
    funext i
    simp [runVector]
  rw [e,Fintype.card_subtype]
  have m : (List.finRange l.length).map l.get = l := by
    simp
  conv_rhs => arg 1; arg 2; rw [← m]
  rw [List.filter_map,List.length_map]
  have nd := (List.nodup_finRange l.length).filter ((fun x => decide (x = r)) ∘ l.get)
  rw [← List.toFinset_card_of_nodup nd]
  congr 1
  ext i
  simp

theorem ribbon_nondark {x : Colors.Chart n} (h : x.real g q f d M z) :
    Run.dark ∉ (anon z x).strip.centers ∧ Run.dark ∉ (anon z x).strip.fresh := by
  have m (A : Finset (Fin n)) (sub : A ⊆ participants x.run) : Run.dark ∉ ribbon x.run A := by
    intro u
    obtain ⟨i,hi,e⟩ := List.mem_map.mp u
    exact (mem_filter.mp (sub (by simpa using hi))).2 e
  rw [show (anon z x).strip.centers = ribbon x.run (find z .centered) from rfl,
    show (anon z x).strip.fresh = ribbon x.run (x.new z) from rfl]
  apply And.intro
  · apply m; rw [participants_eq h]; exact subset_union_left
  apply m; rw [participants_eq h]; exact subset_union_right

#print axioms vector_count
#print axioms ribbon_nondark

end Coins.Account.CarrierFinite
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
