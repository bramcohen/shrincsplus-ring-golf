import Uniform2754OrderedSurvivorBranch
import Uniform2754OrderedClosedSparse
import Uniform2754OrderedContinuingPacket
import Uniform2754ChainOrderedProofRoles
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired

namespace Continuing
variable {s : ℕ}

namespace Survival
variable {p : Fin 44} {d g l : ℕ}

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {i : ℕ} {A V : Finset (Core k)} {M : ℚ} {w : Path}

theorem liveSparse (h : Slice k A w j M .centered) (hi : j+1 ≤ 44) :
    Sparse (routeOf k) blank A (j+1) M :=
  sparseMono _ (Reentry.Partial.Ordered.closedSparse hi h.closed) (Subset.refl _) h.mass

theorem splitLive (h : Slice k A w j M .centered) (sub : V ⊆ A)
    (short : l ≤ 3) (top : j+1+l ≤ 44)
    (sel : ∀ a ∈ V, piece (routeOf k a) w (j+1) l i) :
    Sparse (routeOf k) blank V (j+1+depth l i) (M/2^depth l i) :=
  pieceSparse _ (liveSparse h (by omega)) sub (fun a ha => h.live rfl a (sub ha)) short top sel

theorem paidLive (h : Slice k A w j M .centered) (sub : V ⊆ A)
    (short : l ≤ 3) (top : j+1+l ≤ 44)
    (sel : ∀ a ∈ V, piece (routeOf k a) w (j+1) l i) :
    (V.card:ℚ) ≤ M/2^depth l i :=
  sparseCount (splitLive h sub short top sel)
#print axioms paidLive
end Survival
end Continuing
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
