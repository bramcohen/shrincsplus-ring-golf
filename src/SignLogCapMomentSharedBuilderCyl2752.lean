import SignLogCapMomentCylinder2752
import SignLogTarget2752

/-! Refine a stage observation by the actual common builder transcript.
See docs/reduction/SharedBuilderCylinders2752.md. -/

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf OracleComp Alias29.Contest
open Alias29.U2752.MaskClasses (row2752)
open SignerLog.Scan.TargetStages (common)
open Uniform2752.Asked (calls)
open Finset
open scoped BigOperators
open Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000

def builderReadSet {D : Finset Query} {α : Type} (m : Message) (prog : OracleComp HashSpec α)
    (g : D → BitVec 256) : Finset D :=
  univ.filter fun q => q.val ∈ calls (hashOf ((m,g) : Sample D)) prog

def builderObservation {D : Finset Query} {α : Type} (m : Message) (prog : OracleComp HashSpec α)
    (g : D → BitVec 256) : D → Option (BitVec 256) :=
  fun q => if q ∈ builderReadSet m prog g then some (g q) else none

private theorem builder_agree_on_calls {D : Finset Query} {α : Type}
    (m : Message) (prog : OracleComp HashSpec α) {z g : D → BitVec 256}
    {S : Finset D} (held : Cyl (S ∪ builderReadSet m prog z) (fun q => z q.val) g) :
    ∀ q ∈ calls (hashOf ((m,z) : Sample D)) prog, hashOf ((m,g) : Sample D) q = hashOf ((m,z) : Sample D) q := by
  intro q read
  by_cases inside : q ∈ D
  · let coord : D := ⟨q,inside⟩
    have mem : coord ∈ builderReadSet m prog z := mem_filter.mpr ⟨mem_univ _,read⟩
    have agree := held ⟨coord,mem_union_right _ mem⟩
    change hashOf ((m,g) : Sample D) coord = hashOf ((m,z) : Sample D) coord
    simpa only [hashOf_mem] using agree
  · rw [hashOf_out (x := (m,g)) inside,hashOf_out (x := (m,z)) inside]

theorem builder_observation_cylinder {D : Finset Query} {α : Type}
    (m : Message) (prog : OracleComp HashSpec α) {S : Finset D} {v : S → BitVec 256}
    {z g : D → BitVec 256} (origin : Cyl S v z) :
    (Cyl S v g ∧ builderObservation m prog g = builderObservation m prog z) ↔
      Cyl (S ∪ builderReadSet m prog z) (fun q => z q.val) g := by
  constructor
  · rintro ⟨stay,equal⟩ q
    rcases mem_union.mp q.property with old | new
    · exact (stay ⟨q.val,old⟩).trans (origin ⟨q.val,old⟩).symm
    · have value := congrFun equal q.val
      unfold builderObservation at value
      rw [if_pos new] at value
      split at value
      · exact Option.some.inj value
      · cases value
  · intro held
    refine ⟨fun q => (held ⟨q.val,mem_union_left _ q.property⟩).trans (origin q),?_⟩
    have same := calls_on_calls (hashOf ((m,z) : Sample D)) (hashOf ((m,g) : Sample D)) prog
      (builder_agree_on_calls m prog held)
    have sameSet : builderReadSet m prog g = builderReadSet m prog z := by
      unfold builderReadSet
      rw [same]
    funext q
    unfold builderObservation
    rw [sameSet]
    split
    next new => exact congrArg some (held ⟨q,mem_union_right _ new⟩)
    next => rfl

theorem builder_cylinder_replay {D : Finset Query} {α : Type}
    (m : Message) (prog : OracleComp HashSpec α) {S : Finset D} {z g : D → BitVec 256}
    (held : Cyl (S ∪ builderReadSet m prog z) (fun q => z q.val) g) :
    evalWithAnswerFn (hashOf ((m,g) : Sample D)) prog =
        evalWithAnswerFn (hashOf ((m,z) : Sample D)) prog ∧
      calls (hashOf ((m,g) : Sample D)) prog = calls (hashOf ((m,z) : Sample D)) prog := by
  have agree := builder_agree_on_calls m prog held
  exact ⟨Uniform2752.Asked.eval_on_calls _ _ _ agree,calls_on_calls _ _ _ agree⟩

theorem labelled_unread_after_builder {D : Finset Query} {α : Type}
    (m : Message) (prog : OracleComp HashSpec α) {S : Finset D} {z : D → BitVec 256}
    (ordinary : ∀ q ∈ calls (hashOf ((m,z) : Sample D)) prog, common q)
    {q : D} (unread : q ∉ S) {address : Uniform2752.Reuse.Mask.Addr}
    (labelled : row2752 q.val = some address) : q ∉ S ∪ builderReadSet m prog z := by
  intro mem
  rcases mem_union.mp mem with old | new
  · exact unread old
  · have raw := (mem_filter.mp new).2
    have none := (ordinary q.val raw).2
    rw [labelled] at none
    cases none

/-- The finite index of realized builder transcripts on the observed class. -/
abbrev BuilderFiber {D : Finset Query} {α : Type} (m : Message) (prog : OracleComp HashSpec α)
    (S : Finset D) (v : S → BitVec 256) :=
  { tr : D → Option (BitVec 256) // ∃ z, Cyl S v z ∧ builderObservation m prog z = tr }

def BuilderFiber.sample {D : Finset Query} {α : Type} {m : Message} {prog : OracleComp HashSpec α}
    {S : Finset D} {v : S → BitVec 256} (a : BuilderFiber m prog S v) : D → BitVec 256 :=
  Classical.choose a.property

theorem builder_fiber_partition {D : Finset Query} {α : Type}
    (m : Message) (prog : OracleComp HashSpec α) (S : Finset D) (v : S → BitVec 256) :
    let P := fun (a : BuilderFiber m prog S v) =>
      Cyl (S ∪ builderReadSet m prog a.sample) (fun q => a.sample q.val)
    (∀ g, Cyl S v g ↔ ∃ a, P a g) ∧
      (∀ a b g, P a g → P b g → a = b) := by
  intro P
  have fiber (a : BuilderFiber m prog S v) (g : D → BitVec 256) :
      P a g ↔ Cyl S v g ∧ builderObservation m prog g = a.val := by
    obtain ⟨inside,eq⟩ := Classical.choose_spec a.property
    rw [← eq]
    exact (builder_observation_cylinder m prog (z := a.sample) (g := g) inside).symm
  constructor
  · intro g
    constructor
    · intro h
      let a : BuilderFiber m prog S v := ⟨builderObservation m prog g,g,h,rfl⟩
      exact ⟨a,(fiber a g).mpr ⟨h,rfl⟩⟩
    · rintro ⟨a,h⟩
      exact ((fiber a g).mp h).1
  · intro a b g ha hb
    exact Subtype.ext (((fiber a g).mp ha).2.symm.trans ((fiber b g).mp hb).2)

#print axioms builder_observation_cylinder
#print axioms builder_cylinder_replay
#print axioms labelled_unread_after_builder
#print axioms builder_fiber_partition

end
end Alias29.U2752.LogCap.Price
