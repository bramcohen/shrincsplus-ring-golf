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
variable {xs ys : Demand n}
theorem Regular.headInj (r : Regular xs) : Set.InjOn (home xs) (owners xs:Set (Fin n)) := by
  intro a ha b hb e
  apply tagInj r.nd
  simpa only [home,tag,if_pos (show a∈owners xs from ha),if_pos (show b∈owners xs from hb)]
    using congrArg (Sum.inl (β := Fin n)) e

theorem Regular.firsts (r : Regular xs) :
    (owners xs).image (home xs)=(xs.map forget).toFinset\seen xs := by
  ext t
  constructor
  · intro h
    obtain ⟨a,m,rfl⟩ := mem_image.mp h
    exact mem_sdiff.mpr ⟨List.mem_toFinset.mpr (List.mem_map_of_mem (headSpec a m).1),r.notSeen m⟩
  intro h
  obtain ⟨a,b⟩ := mem_sdiff.mp h
  obtain ⟨z,m,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp a)
  have g : z=heads xs z.key := by by_contra d;exact b (r.second m d).1
  exact mem_image.mpr ⟨z.key,owns m,congrArg forget g.symm⟩

def fromTile (l : List Tile) (s : Finset Tile) (z : Tile) : Tile :=
  if z∈s then if h : ∃ t∈l,sideOf t z then h.choose else z else z

theorem Regular.locate (r : Regular xs) {z} (m : z∈xs) :
    fromTile (xs.map forget) (seen xs) (forget z)=home xs z.key := by
  by_cases eq : z=heads xs z.key
  · have g := r.notSeen (owns m)
    have t : forget z=home xs z.key := congrArg forget eq
    unfold fromTile
    rw [t,if_neg g]
  obtain ⟨u,w⟩ := r.second m eq
  have g : home xs z.key∈xs.map forget := List.mem_map_of_mem (headSpec _ (owns m)).1
  have e : ∃ t∈xs.map forget,sideOf t (forget z) := ⟨_,g,w⟩
  rw [fromTile,if_pos u,dif_pos e]
  exact r.unique _ _ _ e.choose_spec.1 g e.choose_spec.2 w

theorem Regular.roles (r : Regular xs) :
    (xs.map Mark.key).map (tag xs) =
      (xs.map forget).map (fun z => Sum.inl (β := Fin n) (fromTile (xs.map forget) (seen xs) z)) := by
  rw [List.map_map,List.map_map]
  refine List.map_congr_left fun z m => ?_
  simp only [Function.comp_apply,tag,if_pos (owns m),r.locate m]
  rfl

theorem Regular.bits (r : Regular xs) :
    extraBits xs = ∑ z∈seen xs,(10-(fromTile (xs.map forget) (seen xs) z).1) := by
  unfold seen
  rw [sum_image r.inj]
  exact sum_congr rfl fun a h => by
    have w := r.locate (lateSpec h).1;unfold seen at w;rw [here,w,(lateSpec h).2.1]
    rfl

theorem classify (r : Regular xs) (q : Regular ys)
    (p : xs.map forget=ys.map forget) (e : seen xs=seen ys) :
    code xs=code ys := by
  have eq : (owners xs).image (home xs)=(owners ys).image (home ys) := by rw [r.firsts,q.firsts,p,e]
  have g := congrArg Finset.card eq
  rw [card_image_of_injOn r.headInj,card_image_of_injOn q.headInj] at g
  have ord : links xs=links ys := by
    rw [←keyLinks r.nd,←keyLinks q.nd,r.roles,q.roles,p,e]
  unfold code
  rw [g,ord,r.bits,q.bits,p,e]
#print axioms classify
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

