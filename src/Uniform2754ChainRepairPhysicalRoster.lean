import Uniform2754ChainRepairPhysicalSplit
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

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

open Wide.Repair.Hybrid

theorem roster (X : Stamps I) (A B : Finset I)
    (safe : ∀ i,(Hybrid.stamped i X).length ≤ 1)
    (inPool : ∀ i v,v∈Hybrid.stamped i X → i∈if v.now then A else B) :
    names X ∈ labelings A B (stType X) := by
  induction X generalizing A B with
  | nil => simp [names,stType,labelings]
  | cons x X ih =>
    obtain ⟨v,U⟩ := x
    have sub : U ⊆ if v.now then A else B := fun i hi =>
      inPool i v (by simp [Hybrid.stamped,hi])
    have fin (i) : (Hybrid.stamped i X).length ≤ 1 := by
      have h := safe i
      rw [Hybrid.stamped,List.length_append] at h
      omega
    have dis (i y) (h : y∈Hybrid.stamped i X) : i∉U := by
      intro e
      have t := safe i
      simp [Hybrid.stamped,e] at t
      simp [t] at h
    have live (i w) (h : w∈Hybrid.stamped i X) : i∈if w.now then A else B :=
      inPool i w (by rw [Hybrid.stamped]; exact List.mem_append_right _ h)
    simp only [names,stType,List.map_cons,labelings,decide_eq_true_eq]
    refine mem_biUnion.mpr ⟨U,mem_powersetCard.mpr ⟨sub,rfl⟩,mem_image.mpr ⟨names X,
      ih _ _ fin ?_,rfl⟩⟩
    intro i y hy
    have a := live i y hy
    have b := dis i y hy
    by_cases u : y.now <;> by_cases t : v.now <;> simp [u,t,b] at a ⊢ <;> exact a
#print axioms roster
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

