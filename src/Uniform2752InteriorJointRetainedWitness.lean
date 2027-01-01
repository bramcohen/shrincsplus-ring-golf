import Uniform2752InteriorJointOriginalWitness

/-! JointOriginalWitness2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Contacts Contacts.Cover Contacts.Sieve.Large PhysicalRanks
open Short2755.Primary.RootGame.Alias29.Reentry
open Paths Batch InteriorFoldRecur Sites
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 24000
variable {k : Fin 3} {q : ℕ}
variable (k : Fin 3) (lo : 4 ≤ q) (hi : q ≤ 28) (menu : Finset Arc → ℕ)
  (c : Case) (u : Trace11) (z : Finset (Fin q) × Offsets)
  (t : Columns (finalState u).2.2.1.val z.2)
local notation "S" => fromTickets k q lo hi menu
local notation "Idx" => (RosterFor q u z.2 × TermIndex q)
local notation "piece" => termPiece k lo hi menu c u z t

theorem pieceWitness (a : Bucket q) (r : Ticket) (j : Idx) (nz : piece a r j ≠ 0) :
    let Y := putCols k j.1 (a,r) (Sum.elim t.2.1 t.2.2,t.1)
    let d := S.get Y.1 Y.2
    ∀ x : FullIndex (requestDesc d j.2),
      let P := activeRequest d (requestDesc d j.2) a r x
      ∃ l, leastLabel P = some l ∧ P l ∧ ∀ i, P i → l ≤ i := by
  unfold termPiece at nz
  split at nz
  · exact (nz rfl).elim
  exact originalWitness k j.1 a r (Sum.elim t.2.1 t.2.2,t.1) lo hi menu j.2 nz

theorem retainedWitness {J : Type} (f : J ↪ Fin q) (a : Bucket q) (r : Ticket)
    (tag : Pins J) (i : TermIndex q) :
    let Y := putCols k f (a,r) tag
    let d := S.get Y.1 Y.2
    ∀ x : ↥d.raw.largeArcs,
      leastLabel (activeRequest d (requestDesc d i) a r (.inl x)) =
        leastLabel (endpoint k Y.1 Y.2 x.val) := by
  intro Y d x
  apply congrArg leastLabel
  funext l
  apply propext
  exact (markerPins k f a r tag d.firstFrame (d.raw.date.val+1) x.val.1.val x.val.2.val
    (by have := d.raw.date.isLt; have := x.val.1.isLt; omega) l).symm

theorem compulsoryWitness {J : Type} (f : J ↪ Fin q) (a : Bucket q) (r : Ticket)
    (tag : Pins J) (i : TermIndex q) :
    let Y := putCols k f (a,r) tag
    let d := S.get Y.1 Y.2
    S.family.E Y.1 Y.2 → ∀ s l, d.raw.compulsoryArr = some (s,l) →
      ∃ x : ↥d.raw.largeArcs, Direct.near x.val ∧
        leastLabel (activeRequest d (requestDesc d i) a r (.inl x)) = some l := by
  intro Y d ev s l eq
  change (placement k Y.1 Y.2).forced = some (s,l) at eq
  have aux (L : Placement q) (sh : shared k Y.1 Y.2 L) (h : L.forced = some (s,l)) :
      ∃ x, retained k Y.1 Y.2 x ∧ leastLabel (endpoint k Y.1 Y.2 x) = some l := by
    rcases sh with ⟨rfl,_⟩ | ⟨x,j,ret,least,_,branches⟩
    · simp [plain] at h
    rcases branches with ⟨_,_,_,_,_,rfl⟩ | ⟨_,_,day,_,rfl⟩
    · simp [plain] at h
    try simp only at h
    split at h
    · have same : j = l := congrArg Prod.snd (Option.some.inj h)
      exact ⟨x,ret,same ▸ least⟩
    · contradiction
  obtain ⟨x,ret,least⟩ := aux _ (placed ev.1) eq
  exact ⟨⟨x,ret.1⟩,ret.2,(retainedWitness k lo hi menu f a r tag i ⟨x,ret.1⟩).trans least⟩

#print axioms pieceWitness
#print axioms retainedWitness
#print axioms compulsoryWitness
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
