import Uniform2752ReaderPhysicalFill

/-! Exactly the unprescribed gate cells survive the physical free-set filter.
See ReaderMeasureSpace2752, Identifying physical free chain cells. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical.Data
open ShrincsGolf
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (DigTab)
open Uniform2754.Compiler.Tape.ReaderService
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 26000

variable {sz : Sizes} {V : Type} (d : Data sz V) (p : SitePlan sz)
    (H : DigTab) (o : Message → Lookup) (sk : SecretKey)

theorem free_gate {q : Query} {s : GCell (d.fs o)} (e : gateAt (d.fs o) q = some s) :
    q ∈ d.free p H o sk ↔ ¬ (d.fs o s.1).Presc s.2 := by
  obtain ⟨miss,off⟩ := d.gd p H o q s e
  have ng : ¬ Gen sk q := by
    rintro (a | a)
    · exact off (.inl a.1)
    · exact off (.inr a.2.1)
  have nd : ¬ FreeDeep (d.layer p H o) q := by
    rintro ⟨c,h,_⟩
    rw [miss] at h
    contradiction
  rw [free,freeP,Nfree,Finset.mem_filter,N0,Finset.mem_union,mem_Ndeep,mem_N1]
  simp only [nd,false_or,ng,and_true,FreeGate,e,Option.some.injEq]
  constructor
  · rintro ⟨t,rfl,h⟩
    exact h
  · exact fun h => ⟨s,rfl,h⟩

theorem free_upper {q : Query} (hq : q ∈ d.U.cells) :
    q ∈ d.free p H o sk ↔ ¬ d.U.Presc q := by
  have dec : (d.fs o 3).decode q = some (⟨q,hq⟩ : {q // q ∈ d.U.cells}) := by
    change (@dite _ (q ∈ d.U.cells) (Classical.propDecidable _) (fun h => some ⟨q,h⟩)
      (fun _ => none)) = some (⟨q,hq⟩ : {q // q ∈ d.U.cells})
    rw [dif_pos hq]
  exact d.free_gate p H o sk (gateAt_of_decode (d.fs o) d.disjoint dec)

theorem free_chain {q : Query} (hq : d.domain.chain q) :
    q ∈ d.free p H o sk ↔ ¬ d.U.phys q := by
  have cell : q ∈ d.U.cells := (mem_upper d.domain d.rawU q).mpr (.inl hq)
  have ch : d.U.chain q := hq
  rw [d.free_upper p H o sk cell,UData.Presc,if_pos ch]

#print axioms free_gate
#print axioms free_upper
#print axioms free_chain
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Physical.Data
