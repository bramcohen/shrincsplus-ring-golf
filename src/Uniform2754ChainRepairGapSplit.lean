import Uniform2754ChainRepairGapRoles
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


namespace GapEdges
variable {xs ys : Demand n} {f : FrameOf} {p : Tapes (Fin n)} {t : ℕ} {y g : ℤ}

theorem noCopies (h : Split f p t y g xs ys) :
    ((xs++ys).map forget).Nodup := by
  let D := profile f p t 11
  apply List.Nodup.of_map (fun z : Tile => Cover.L 11 z.1 z.2)
  rw [List.map_map]
  change ((xs++ys).map D.left).Nodup
  rw [List.map_append,List.nodup_append']
  refine ⟨h.before.uniqueLeft,?_,?_⟩
  · apply List.Nodup.of_map (fun z : ℤ => 2048-z)
    rw [List.map_map]
    exact Band.Trail.unique _ h.after
  intro x u v
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp u
  obtain ⟨b,n,e⟩ := List.mem_map.mp v
  have l : D.left a < y+(g-1) := (Band.sided h.before a m).2.1
  have r : 2048-D.left b ≤ 2048-y-g := (Band.sided h.after b n).2.2
  omega

theorem roleBefore (z : Tile) (a : Mark (Fin n)) (h : sideOf (forget a) z) :
    Cover.role a = Sum.inr (decide (z.2<512)) := by
  simp only [sideOf,forget] at h
  unfold Cover.role
  rcases h with ⟨m,⟨e,l⟩|⟨e,l⟩⟩
  · rw [if_pos (show a.i≤9 ∧ a.x=0 by omega),decide_eq_false (by omega)]
  have pos := size_pos a.i
  rw [if_neg (by omega),if_pos (by omega),decide_eq_true l]

theorem regular (h : Split f p t y g xs ys) : Regular (xs++ys) := by
  refine ⟨noCopies h,?_,f,p,t,?_⟩
  · have idx : ∀ z∈(xs++ys).map forget, ∃ i,forget (Sum.elim xs.get ys.get i)=z := by
      intro z m
      obtain ⟨a,u,rfl⟩ := List.mem_map.mp m
      rcases List.mem_append.mp u with b|b
      · obtain ⟨i,rfl⟩ := List.mem_iff_get.mp b
        exact ⟨Sum.inl i,rfl⟩
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp b
      exact ⟨Sum.inr i,rfl⟩
    intro z a b v w
    obtain ⟨i,rfl⟩ := idx a v
    obtain ⟨j,rfl⟩ := idx b w
    intro g r
    have e : i=j := h.roles ((roleBefore _ _ g).trans (roleBefore _ _ r).symm)
    rw [e]
  intro z m
  rcases List.mem_append.mp m with u|u
  · exact (Band.sided h.before z u).1
  exact (Band.sided h.after z u).1

theorem plan {j : ℕ} {i : Fin 63} (d : Plan n k r j i y xs) : Regular xs := by
  obtain ⟨a,g,e⟩ := mem_image.mp d.pattern
  have v := (mem_filter.mp g).2
  rw [←e,sideLists,dif_pos v]
  exact regular v.2.choose_spec.choose_spec.1
#print axioms plan
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

