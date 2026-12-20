import Uniform2754IncompleteWaveEnding
import Uniform2754IncompleteWaveLegChain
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
variable {k : Fin 3} {r : Ticket} {b : Bucket n} {a : Ending n} {u : Stage n} {z : Slip n}

structure Stage.Seen (u : Stage n) (k : Fin 3) (r : Ticket) (b : Bucket n) (B : ℕ) : Prop where
  valid : u.Valid
  model : modelsAt k r b univ B u.x
  masks : ∀ i ∈ u.owners, (u.x i).2 = physicalMask (B/4) r (b i)

theorem survivors32 (h : u.Seen k r b 32) : u.survivors = incoming k r b := by
  ext i
  simp only [Stage.survivors,Stage.owners,Terminal.active,Terminal.liveSet,incoming,
    mem_filter,mem_univ,true_and]
  have eq := (boundary (h.model i (mem_univ _))).2.1
  exact ⟨fun a => eq.mp a.2,fun e => ⟨fun z => by
    have d := eq.mpr e
    rw [z] at d
    contradiction,eq.mpr e⟩⟩

def penaltyAt (B : ℕ) (S : Finset (Fin n)) := penaltyFor (bandGroup B S.card)

def lastLeg (h : u.Seen k r b 32)
    (choice : z ∈ u.choices 32 (penaltyAt 32 (a.s \ incoming k r b))) : Leg n :=
  let c : Transfer n :=
    ⟨u.owners,incoming k r b,z.names,∅,a.s \ incoming k r b,
      by rw [←survivors32 h]; exact filter_subset _ _,
      disjoint_left.mpr (fun _ m p => mem_compl.mp ((u.free choice).1 p) m),
      by simp,disjoint_sdiff,by simp⟩
  ⟨u,z,c,rfl,(survivors32 h).symm,rfl⟩

theorem lastValid (h : u.Seen k r b 32) (ha : a.Realizes k r b) (small : n ≤ 28)
    (choice : z ∈ u.choices 32 (penaltyAt 32 (a.s \ incoming k r b))) :
    let l := lastLeg (a:=a) h choice
    l.Valid 32 ∧ l.EndFits (readBits r 36 8) a.x a.y ∧ l.c.I ∪ l.c.Z = a.s := by
  have d := ha.valid small
  exact ⟨⟨h.valid,choice⟩,⟨rfl,d.1,d.2.1⟩,union_sdiff_of_subset ha.forced.keep⟩

#print axioms lastValid
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
