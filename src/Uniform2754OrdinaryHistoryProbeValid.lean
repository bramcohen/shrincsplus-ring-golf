import Uniform2754OrdinaryHistoryProbeAtom
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe

def allowedAtom : Atom → Prop
  | .turn i => i<44
  | .pair i _ => i ≤ 45
  | .last _ => True
  | .cover _ => False

theorem testsValid (ys : List Bool) (t : ℕ) (x : Site)
    (e : t+ys.length ≤ 46) : ∀ z ∈ tests ys t x,allowedAtom z := by
  induction ys generalizing t x with
  | nil => simp [tests]
  | cons b ys ih =>
    rw [tests]
    intro z h
    rw [List.length_cons] at e
    rcases mem_insert.mp h with rfl|v
    · exact show t ≤ 45 by omega
    exact ih _ _ (by omega) _ v

variable (k : Fin 3) (j : ℕ) (r : Ticket) (b : Bool) (T : Finset Probe)
def batchAtoms := (insert (.early j b) T).biUnion (compileProbe k j r)

theorem validBatch (hj : j<44) (need : ∀ q ∈ T,selected j b q) :
    ∀ z ∈ batchAtoms k j r b T,allowedAtom z := by
  intro z hz
  obtain ⟨q,hq,h⟩ := mem_biUnion.mp hz
  have notCover (u : ℤ) : q ≠ .cover u := by
    rintro rfl
    rcases mem_insert.mp hq with e|e
    · contradiction
    rcases need _ e with d|⟨_,d⟩
    · exact d
    contradiction
  cases q with
  | early i d =>
    rw [compileProbe] at h
    split at h
    · rename_i e
      rcases mem_insert.mp h with rfl|g
      · exact show i<44 by omega
      rw [mem_singleton] at g
      subst z
      exact show i+1 ≤ 45 by omega
    simp at h
  | later i ys =>
    rw [compileProbe] at h
    split at h
    · rename_i e
      rcases mem_insert.mp h with rfl|g
      · exact e.2.1
      exact testsValid ys (i+1) _ (by omega) _ g
    simp at h
  | last i =>
    rw [compileProbe,mem_singleton] at h
    subst z
    exact trivial
  | cover z => exact (notCover z rfl).elim

theorem batchIff (a : Ticket) : avoids k j r b a T ↔
    ∀ z ∈ batchAtoms k j r b T,¬fires k j r a z := by
  constructor
  · rintro ⟨e,g⟩ z hz h
    obtain ⟨q,hq,hz⟩ := mem_biUnion.mp hz
    have hit := (probeHit k j r a q).mpr ⟨_,hz,h⟩
    rcases mem_insert.mp hq with rfl|t
    · exact e hit
    exact g _ t hit
  intro h
  have l (q) (hq : q ∈ insert (.early j b) T) : ¬probe k j r a q := by
    intro e
    obtain ⟨z,hz,m⟩ := (probeHit k j r a q).mp e
    exact h _ (mem_biUnion.mpr ⟨q,hq,hz⟩) m
  exact ⟨l _ (mem_insert_self ..),fun q hq => l _ (mem_insert_of_mem hq)⟩

#print axioms validBatch
#print axioms batchIff
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
