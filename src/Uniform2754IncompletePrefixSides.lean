import Uniform2754IncompletePrefixMapTrail
import Uniform2754IncompletePrefixAttach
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

def intervals : Cover.Band Spot where
  left z := Cover.L 11 z.1 z.2
  right z := Cover.R 11 z.1 z.2
  allowed _ := True

theorem leftTrail (d : ↥(catalog j k L q)) :
    (intervals.side d.val.start).Trail ((L:ℤ)-1) d.val.start (-1) 0 (d.val.left.map Cover.forget) := by
  refine mapTrail _ _ Cover.forget ?_ ?_ ?_ (fitsSample d).split.before
  · intro z; rfl
  · intro z; rfl
  exact fun _ h => ⟨trivial,h.2⟩

theorem rightTrail (d : ↥(catalog j k L q)) :
    ((intervals.flip 2048).side (2048-d.val.start-L)).Trail L (2048-d.val.start-L)
      (-1) 0 (d.val.right.map Cover.forget) := by
  refine mapTrail _ _ Cover.forget ?_ ?_ ?_ (fitsSample d).split.after
  · intro z; rfl
  · intro z; rfl
  exact fun _ h => ⟨trivial,h.2⟩

theorem tileMem (d : ↥(catalog j k L q)) (z : Spot)
    (hz : z ∈ d.val.marks.map Cover.forget) : z ∈ slotsHere 1 11 := by
  obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hz
  have ok := (fitsSample d).allowed m hm
  rw [slotsMem,one_mul]
  exact ⟨ok.1,ok.2.1,ok.2.2.1⟩

#print axioms leftTrail
#print axioms rightTrail
#print axioms tileMem
end Stem.Layout
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
