import Uniform2754IncompletePrefixTagged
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

def candidates (o : Outline) (a : ℕ) : Finset Spot :=
  ((tagged o).toFinset.filter (fun v => v.2 = a)).image Prod.fst

theorem candidate (o : Outline) (a : ℕ) (z : Spot) :
    z ∈ candidates o a ↔ (z,a) ∈ tagged o := by
  constructor
  · intro h
    obtain ⟨⟨u,b⟩,m,e⟩ := mem_image.mp h
    obtain ⟨ok,eq⟩ := mem_filter.mp m
    change u = z at e
    change b = a at eq
    subst u b
    exact List.mem_toFinset.mp ok
  intro h
  exact mem_image.mpr ⟨(z,a),mem_filter.mpr ⟨List.mem_toFinset.mpr h,rfl⟩,rfl⟩

theorem rankMarks (d : ↥(catalog j k L q)) {i : Fin q} (own : i ∈ (plain d).old)
    (z : Spot) :
    z ∈ candidates (outline (plan d)) ((plain d).old.idxOf i) ↔
      ∃ m ∈ d.val.marks, m.key = i ∧ (m.i,m.x) = z := by
  rw [candidate,taggedEq,List.mem_map]
  constructor
  · rintro ⟨m,hm,eq⟩
    have seen : m.key ∈ (plain d).old :=
      (nameMembership d.val.marks m.key).mpr (owns hm)
    have idx : (plain d).old.idxOf m.key = (plain d).old.idxOf i := congrArg Prod.snd eq
    have h := List.getElem?_idxOf seen
    rw [idx,List.getElem?_idxOf own] at h
    exact ⟨m,hm,(Option.some.inj h).symm,congrArg Prod.fst eq⟩
  rintro ⟨m,hm,eq,rfl⟩
  exact ⟨m,hm,by simp [tag,eq]⟩

#print axioms rankMarks
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
