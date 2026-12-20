import Uniform2754IncompletePrefixObserve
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

namespace Stem

abbrev Snapshot (j : Fin 44) (q : ℕ) := View j × (Fin q → View j)

def snapshot (j : Fin 44) (k : Fin 3) (z : Bucket q × Ticket) : Snapshot j q :=
  (observe k j z.2,fun i => observe k j (z.1 i))

def snapshots (j : Fin 44) (k : Fin 3) (q : ℕ) :=
  (univ.filter (fun z : Bucket q × Ticket => deepAt j.val k q z.1 z.2)).image (snapshot j k)

def basis (k : Fin 3) (s : Snapshot j q) : Basis q :=
  ⟨cell k s.1,fun i => cell k (s.2 i)⟩

theorem recognized {s : Snapshot j q} {z : Bucket q × Ticket} :
    (basis k s).holds z ↔ snapshot j k z = s := by
  constructor
  · intro h
    exact Prod.ext h.1 (funext h.2)
  intro e
  subst s
  exact ⟨rfl,fun _ => rfl⟩

theorem recorded {z : Bucket q × Ticket} {w : FrameOf} (e : runAt j k L w z) :
    snapshot j k z ∈ snapshots j k q :=
  mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,e.1.1⟩,rfl⟩

theorem basisReady (d : ↥(Layout.catalog j k L q)) (s : Snapshot j q) :
    (Layout.attach d (basis k s)).Ready k j :=
  ⟨cellOpen _,fun _ => cellOpen _,cellLoose _,fun _ => cellLoose _⟩

#print axioms recognized
#print axioms recorded
#print axioms basisReady
end Stem
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Assembly
