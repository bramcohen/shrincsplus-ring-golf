import Uniform2754IncompleteWaveOneBack
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace EarlyCut
open Terminal
namespace Itinerary
variable {k : Fin 3} {i : Itinerary n} {j : Fin n} {w : Shape n} {bs : List Bool}
variable {r x : Ticket} {b : Bucket n}

theorem realizedTail (h : i.realized k 28 bs w j r x) :
    i.tailView.realized k 32 (bs.drop 4) w j r x := by
  obtain ⟨c,a,m,t,eq,stem,last⟩ := h
  refine ⟨c,a,tailMatch m,⟨t.fin,t.one,t.two⟩,eq,?_,last⟩
  rw [←stem,show 44-28=4+(44-32) by decide,splitRead]
  symm
  simpa only [(readBitsOk ..).1] using List.drop_left
    (l₁ := readBits r 28 4) (l₂ := readBits r 32 (44-32))

theorem lateEnd (endMem : j ∈ i.last.c.Z) :
    Anchored k 32 4 (i.realized k 32 bs w j) (roleMass (w.2 j)) := by
  let v := reframe 32 36 (bs ++ w.1.drop 8) (w.2 j)
  refine ⟨fun a => a = v,?_,?_⟩
  · intro D h
    let _ : DecidableEq Role := Classical.typeDecidableEq _
    have sub : D ⊆ {v} := fun a ha => mem_singleton.mpr (h a ha)
    refine le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ =>
      by unfold roleMass; positivity)) ?_
    rw [sum_singleton]
    exact le_rfl
  intro s y h
  have tr := observedFrom (by decide : 32 ≤ 32) h
  obtain ⟨c,a,_,t,rfl,_,rfl⟩ := h
  have z := t.landing endMem
  have land := moveLanding (by decide : 32 ≤ 36) z
  have e := reframeEq (by decide : 32 ≤ 36) tr z.1
  exact ⟨_,e,by simp only [snapshotRole]; omega,rfl,land.2.1,fun _ => land.2.2⟩

theorem laterPrice (pay : Leg.OneBack k n 32) (m : i.matched k 32 r b)
    (late : j ∈ i.last.late) :
    Anchored k 32 4 (i.realized k 32 bs w j) (i.point 32 w j) := by
  obtain ⟨a,c⟩ := closed m
  rw [point,if_neg (by decide : ¬32=28),one_mul]
  rcases mem_union.mp late with z|rest
  · have useZ := i.last.z.subNames false z
    have delay : i.last.delay j = 4 := if_pos late
    by_cases endMem : j ∈ i.last.c.Z
    · rw [if_pos (show j ∈ i.endSet from mem_union_right _ endMem)]
      have base := pay i.last j (mem_union_right _ useZ) endMem (bs ++ w.1.drop 8) (w.2 j)
      rw [delay] at base
      apply base.restrict
      intro s y h
      have target := observedFrom (by decide : 32 ≤ 32) h
      obtain ⟨u,v,_,f,rfl,_,rfl⟩ := h
      exact ⟨⟨u,f.fin.physical,target,rfl⟩,f.landing endMem⟩
    have off : j ∉ i.endSet := by
      intro h
      have o := i.last.c.live ((mem_union.mp h).resolve_right endMem)
      rw [i.last.owners] at o
      exact disjoint_left.mp i.last.separate o useZ
    rw [if_neg off,mul_one]
    apply (Leg.latePrice (bs:=bs ++ w.1.drop 8) (by decide : 32 ≤ 32)
      c.fin.physical useZ late endMem).restrict
    intro s y h
    have target := observedFrom (by decide : 32 ≤ 32) h
    obtain ⟨u,_,_,f,_,_,rfl⟩ := h
    exact ⟨u,f.fin.physical,target,rfl⟩
  rw [c.fin.young,empty_union] at rest
  obtain ⟨e,free⟩ := mem_sdiff.mp rest
  rw [i.last.owners,i.last.repairs] at free
  rw [Leg.idle (l:=i.last) free,one_mul,if_pos (show j ∈ i.endSet from mem_union_right _ e)]
  exact lateEnd e

#print axioms laterPrice
end Itinerary
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
