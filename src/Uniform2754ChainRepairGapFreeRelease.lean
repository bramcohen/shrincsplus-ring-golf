import Uniform2754ChainRepairGapFreeBook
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
open Forest
variable {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n}
variable (d : Plan n k r j i y xs)

def expired (f : FrameOf) {R h : ℕ} {S : Finset Spot} (a : ↥S ↪ Fin n)
    (sub : S⊆slotsHere R h) (len : 0 < h) (last : j+12+d.w.depth+h-1 ≤ 40) :
    FreeBook.Case n k (j+1) (j+12+d.w.depth+h-1) where
  H := d.target
  A := held k f (j+12+d.w.depth) R (markedHistory d.A xs k r j) (schedule a)
  f := f
  target := d.visibleQ.both (frameStable (by have := d.early; omega) k r)
  prior := by
    have fresh : ∀ u, Exposed k (j+12+d.w.depth) (markedHistory d.A xs k r j u) :=
      fun u => (freezePrimary d.pattern d.early d.vis u).later (by omega)
    have cut (u : Fin n) : stamp (schedule a) u < h := by
      unfold stamp
      cases e : schedule a u with
      | none => exact len
      | some z =>
        obtain ⟨p,_,rfl⟩ := (scheduleIff a u z).mp e
        exact ((slotsMem _).mp (sub p.property)).1
    intro u
    exact (freeze (schedule a) fresh (fun z => by have := cut z;omega) u).later (by
      have := cut u;omega)
  time := last
#print axioms expired
end Plan
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

