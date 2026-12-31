import Uniform2752ReaderLinked

/-! The cell set of PacketLinks.extended, for any linked predicate.
The registered pool never adds a recorded cell. -/
namespace Uniform2754.Compiler.Tape.ReaderService.PacketLinks
open ShrincsGolf
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (L : Query → Prop) (U R : Finset Query)

theorem pool_recorded {q : Query} (hr : q ∈ R) :
    q ∈ U ∪ pool (fun x => L x ∧ x ∉ R) ↔ q ∈ U := by
  rw [Finset.mem_union]
  exact ⟨fun h => h.resolve_right (fun e => (of_pool e).2 hr),Or.inl⟩

theorem pool_intersection :
    (U ∪ pool (fun x => L x ∧ x ∉ R)) ∩ R = U ∩ R := by
  ext q
  rw [Finset.mem_inter, Finset.mem_inter]
  exact ⟨fun h => ⟨(pool_recorded L U R h.2).mp h.1,h.2⟩,
    fun h => ⟨(pool_recorded L U R h.2).mpr h.1,h.2⟩⟩

theorem pool_disjoint :
    Disjoint (U ∪ pool (fun x => L x ∧ x ∉ R)) R ↔ Disjoint U R := by
  rw [Finset.disjoint_left, Finset.disjoint_left]
  exact ⟨fun h _ hu hr => h ((pool_recorded L U R hr).mpr hu) hr,
    fun h _ hu hr => h ((pool_recorded L U R hr).mp hu) hr⟩

theorem pool_new (low : ∀ q, L q → Low q) {q : Query} (old : q ∉ U) :
    q ∈ U ∪ pool (fun x => L x ∧ x ∉ R) ↔ L q ∧ q ∉ R := by
  rw [Finset.mem_union, or_iff_right old]
  exact ⟨fun h => of_pool h,fun h => in_pool (low q h.1) h⟩

end
end Uniform2754.Compiler.Tape.ReaderService.PacketLinks
