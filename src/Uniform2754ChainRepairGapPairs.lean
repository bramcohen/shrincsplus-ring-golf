import Uniform2754ChainRepairGapRaisedPieces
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
variable {xs : Demand n}
def sources (l : List Tile) (s : Finset Tile) :=
  s.image (fromTile l s)

def legal (l : List Tile) (s : Finset Tile) :=
  s ⊆ l.toFinset ∧ Set.InjOn (fromTile l s) (s : Set Tile) ∧
  ∀ z∈s, z.1=10 ∧ fromTile l s z∈l ∧ sideOf (fromTile l s z) z

theorem Regular.matching (r : Regular xs) : legal (xs.map forget) (seen xs) := by
  refine ⟨r.subset,?_,?_⟩
  · intro u hu v hv eq
    obtain ⟨a,p,rfl⟩ := mem_image.mp hu
    obtain ⟨b,q,rfl⟩ := mem_image.mp hv
    rw [here,here,r.locate (lateSpec p).1,r.locate (lateSpec q).1,
      (lateSpec p).2.1,(lateSpec q).2.1] at eq
    exact congrArg (here xs) (r.headInj (mem_filter.mp p).1 (mem_filter.mp q).1 eq)
  intro u hu
  obtain ⟨a,p,rfl⟩ := mem_image.mp hu
  obtain ⟨l,k,lt⟩ := lateSpec p
  rw [here,r.locate l,k]
  have ne : late xs a ≠ heads xs (late xs a).key := by
    rw [k]
    exact fun e => by rw [e] at lt;omega
  have w := (r.second l ne).2
  rw [k] at w
  obtain ⟨f,t,j,h⟩ := r.valid
  obtain ⟨m,g,_⟩ := headSpec a (mem_filter.mp p).1
  have h1 := (h _ m).2
  have h2 := (h _ l).2
  rw [g] at h1
  rw [k] at h2
  exact ⟨(side h1 h2 lt (Nat.le_of_lt_succ (h _ l).1)).1,List.mem_map_of_mem m,w⟩

def survivors (l : List Tile) (s : Finset Tile) :=
  l.filter (fun z => decide (z∉sources l s))

def retained (xs : Demand n) :=
  xs.filter (fun z => decide (forget z∉sources (xs.map forget) (seen xs)))

theorem retainedMap (xs : Demand n) :
    (retained xs).map SheetMass.bare = survivors (xs.map forget) (seen xs) := by
  rw [survivors,List.filter_map]
  rfl

theorem Regular.lastKept (r : Regular xs) {a} (m : a∈names xs) :
    latest xs a ∈ retained xs := by
  obtain ⟨l,k,v⟩ := latestSpec xs m
  apply List.mem_filter.mpr
  refine ⟨l,decide_eq_true ?_⟩
  intro u
  obtain ⟨z,h,p⟩ := mem_image.mp u
  obtain ⟨b,w,rfl⟩ := mem_image.mp h
  obtain ⟨f,i,t⟩ := lateSpec w
  rw [here,r.locate f,i] at p
  have q := List.inj_on_of_nodup_map r.nd (headSpec b (mem_filter.mp w).1).1 l p
  have ab := (headSpec b (mem_filter.mp w).1).2.1.symm.trans ((congrArg Mark.key q).trans k)
  subst b
  have le := v _ f i
  rw [q] at t
  omega
#print axioms Regular.lastKept
end GapEdges
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

