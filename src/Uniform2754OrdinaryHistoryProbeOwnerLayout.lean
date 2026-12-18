import Uniform2754OrdinaryHistoryOverlap
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.Assignment
open Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.Overlap
variable {D E F N W : Type} [Fintype D] [Fintype E] [Fintype F] [Fintype N] [Fintype W]
  [DecidableEq D] [DecidableEq E] [DecidableEq F] [DecidableEq N] [DecidableEq W]
  {U : Finset D} {B : Finset E} {r : ℕ}


abbrev Owners (D E F N W : Type) := (D ↪ N) × (E ↪ N) × (F ↪ W)

def whereShared (x : Owners D E F N W) := univ.filter fun e => ∃ d,x.2.1 e=x.1 d
def mayShare (U : Finset D) (x : Owners D E F N W) := ∀ e d,x.2.1 e=x.1 d → d ∈ U
def rows (U : Finset D) (E F N W : Type) [Fintype E] [Fintype F] [Fintype W] [Fintype N]
    [DecidableEq N] [DecidableEq W] (r : ℕ) : Finset (Owners D E F N W) :=
  univ.filter fun x => mayShare U x ∧ (whereShared x).card=r

def link (p : Layout U B F N W) : E ↪ (D ⊕ ↥(Bᶜ)) :=
  ⟨fun e => if h : e ∈ B then .inl (p.1 ⟨e,h⟩).val else .inr ⟨e,mem_compl.mpr h⟩, by
    intro a b eq
    dsimp only at eq
    split at eq <;> split at eq
    · exact congrArg Subtype.val (p.1.injective (Subtype.ext (Sum.inl.inj eq)))
    · contradiction
    · contradiction
    exact congrArg Subtype.val (Sum.inr.inj eq)⟩

omit [Fintype D] [Fintype F] [Fintype N] [Fintype W] [DecidableEq D] [DecidableEq F]
    [DecidableEq N] [DecidableEq W] in
theorem linkEq (p : Layout U B F N W) (e : E) :
    link p e = if h : e ∈ B then .inl (p.1 ⟨e,h⟩).val else .inr ⟨e,mem_compl.mpr h⟩ := rfl

def emit (p : Layout U B F N W) : Owners D E F N W :=
  (⟨fun d => p.2.1 (.inl d),fun _ _ h => Sum.inl.inj (p.2.1.injective h)⟩,
    (link p).trans p.2.1,p.2.2)

omit [Fintype D] [Fintype F] [Fintype N] [Fintype W] [DecidableEq D] [DecidableEq F]
    [DecidableEq N] [DecidableEq W] in
theorem linked (p : Layout U B F N W) (e : E) (d : D) :
    (emit p).2.1 e=(emit p).1 d ↔ ∃ h : e ∈ B,(p.1 ⟨e,h⟩).val=d := by
  change p.2.1 (link p e)=p.2.1 (.inl d) ↔ _
  rw [p.2.1.injective.eq_iff]
  by_cases k : e ∈ B <;> simp [linkEq,k]

omit [Fintype F] [Fintype N] [Fintype W] [DecidableEq D] [DecidableEq F]
    [DecidableEq W] in
theorem shared (p : Layout U B F N W) : whereShared (emit p)=B := by
  ext e
  simp only [whereShared,mem_filter,mem_univ,true_and,linked]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩

omit [Fintype D] [Fintype F] [Fintype N] [Fintype W] [DecidableEq D] [DecidableEq F]
    [DecidableEq N] [DecidableEq W] in
theorem emitInj : Function.Injective (emit (U:=U) (B:=B) (F:=F) (N:=N) (W:=W)) := by
  intro p q h
  have x (d : D) : p.2.1 (.inl d)=q.2.1 (.inl d) := congrArg (fun a => a.1 d) h
  have y (e : E) : p.2.1 (link p e)=q.2.1 (link q e) := congrArg (fun a => a.2.1 e) h
  have m : p.2.1=q.2.1 := by
    apply Function.Embedding.ext
    rintro (d|e)
    · exact x d
    simpa [linkEq,mem_compl.mp e.property] using y e.val
  refine Prod.ext ?_ (Prod.ext m (congrArg (fun a => a.2.2) h))
  apply Function.Embedding.ext
  intro e
  have he := y e.val
  rw [m] at he
  have s := q.2.1.injective he
  exact Subtype.ext (by simpa [linkEq,e.property] using s)

#print axioms emitInj
end Seam.Assignment
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
