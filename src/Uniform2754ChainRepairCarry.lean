import Uniform2754ChainRepairDecode
import Uniform2754HighSourceOrbitFirstRoleSilence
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

namespace Plan
variable {q z : ℕ} {b : Bucket n} {ys : OrderedOffers n} {i : Fin n}

theorem sleeping (h : viable q z 28 k x b ys) (m : i∈marksOf ys.1) :
    i ∉ Wide.Repair.direct k b x 32 := by
  have init := h.2
  rw [if_pos rfl] at init
  obtain ⟨⟨j,t⟩,ht,e⟩ := List.mem_map.mp (List.mem_toFinset.mp m)
  change j=i at e
  subst j
  obtain ⟨xs,xm,tm⟩ := List.mem_flatten.mp ht
  have hit := init.2 xs xm (i,t) tm
  obtain ⟨y,l,u,g⟩ := inGroup.hit hit
  have pos := size_pos t.j
  have mark : markAt (Event.path k (b i)) (Event.path k x) (28+t.d.val) t.j y :=
    ⟨l,by change y ≤ size t.j/2 at u;omega,g⟩
  intro a
  apply (mem_filter.mp a).2
  refine ⟨trivial,?_⟩
  intro d hd
  change y ≤ size t.j/2 at u
  exact afterSilent mark t.small (by omega) (by omega : 28+t.d.val < 32+d) (by omega)

def replayEvent (s : Shape n) (i : Fin n) (t : ℕ) :=
  Reentry.emit (loc 28 (s.2 i) t) (turnAt 28 (s.2 i) t)
    (loc 28 (origin s.1) t) (turnAt 28 (origin s.1) t)

theorem eventEq {s : Shape n} (h : s.1=readBits x 28 18)
    (u : contact k 28 x (b i) (s.2 i)) (l : (s.2 i).lag < 4)
    {t : ℕ} (lo : 32 ≤ t) (hi : t < 46) :
    replayEvent s i t = Reentry.event (Event.path k (b i)) (Event.path k x) t := by
  let z := (Event.path k x).site 28
  have p : tracks k z 28 (s.2 i) (b i) := ⟨u.1.2.1,u.2⟩
  have y : tracks k z 28 (origin s.1) x := by rw [h];exact targetTracks k x (by decide)
  have a : 28+(s.2 i).lag ≤ t := by omega
  have f : 28+(origin s.1).lag ≤ t := by unfold origin;dsimp;omega
  unfold replayEvent
  rw [p.pos a hi.le,p.dir a hi,y.pos f hi.le,y.dir f hi]
  simp only [Reentry.event,Reentry.emit,←normalStep z (by omega : 28 ≤ t),normalEq]
#print axioms sleeping
#print axioms eventEq
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

