import Uniform2754IncompletePrefixSchedule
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
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Forest
variable {f : FrameOf} {p : Tapes (Fin q)} {h : ℕ} {g d l r N : ℤ}

def project (m : Mark (Fin q)) : Spot := (m.i,m.x)

def arcs (g : ℤ) (h : ℕ) : Cover.Band Spot where
  left z := Cover.L h z.1 z.2
  right z := min (g*size h) ((2*z.2+1)*size (h-z.1-1))
  allowed z := z ∈ slotsHere g h

theorem trace {xs : List (Mark (Fin q))}
    (tr : ((Many.fields f p t h g).clip N).Trail d N l r xs) :
    ((arcs g h).clip N).Trail d N l r (xs.map project) := by
  induction tr with
  | done => exact .done
  | @take l r x xs u v tr ih =>
    refine Cover.Band.Trail.take ?_ ?_ ih
    · exact ⟨(slotsMem _).mpr ⟨u.1.1,u.1.2.1,u.1.2.2.1⟩,u.2⟩
    exact v

theorem distinct {xs : List Spot} (tr : ((arcs g h).clip N).Trail d N l r xs) :
    xs.Nodup := by
  exact List.nodup_iff_injective_get.mpr fun i j e =>
    Cover.Band.inject tr (congrArg ((arcs g h).clip N).right e)

theorem inside {xs : List Spot} (tr : ((arcs g h).clip N).Trail d N l r xs) :
    xs.toFinset ⊆ slotsHere g h := by
  intro z hz
  exact (Cover.Band.Trail.after _ tr z (List.mem_toFinset.mp hz)).1

#print axioms trace
#print axioms distinct
#print axioms inside
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
