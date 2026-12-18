import Uniform2754OrdinaryHistoryProbeTreeContract
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Tree
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {w : Path} {J : Type} [Fintype J] (v : J → ℚ) (ranks : Ranks J)
    {t : ℕ} {S : Finset Probe}

variable {N : Type} [Fintype N] (c : N → PhysicalRanks.Column) (j : N → J)
    (lo : 36 ≤ t) (hi : t<44)
    (keep : ∀ ys ∈ words (45-t),Probe.later t ys ∈ S)
    (R : Finset Probe)

variable [DecidableEq J] (j0 : J)

include lo hi keep in
theorem marginShift (tot : ∑ i,v i=1) (w : Path)
    (other : ∀ ys,Probe.later t ys ∉ R)
    {x : Leaves} (hx : x ∈ all (45-t)) :
    Center.margin j0 v S w ranks (R ∪ family t (paths x)) =
    remaining v ranks S w lo (R ∪ family t (paths x)) - blocked x := by
  rw [Center.marginEq j0 v S tot,remaining]
  let L := family t (paths x)
  have h : (∑ u ∈ sitesOf w lo,Center.occupancy v S w ranks (R ∪ L) u) =
      ∑ u ∈ sitesOf w lo,Center.occupancy v S w ranks L u := by
    apply sum_congr rfl
    exact fun u hu => isolate v ranks w lo hi _ _ (by intro ys;simp [other]) u hu
  rw [←sum_sdiff (subset_univ (sitesOf w lo)),h,sub_add_eq_sub_sub,
    used v ranks tot w lo hi hx (fun y h => keep y (selected hx h))]

def charge (j0 : J) (v : J → ℚ) (ranks : Ranks J) (S : Finset Probe)
    (w : Path) (c : N → PhysicalRanks.Column) (j : N → J)
    (r : ℕ) (R : Finset Probe) (b : ℚ) :=
  (Center.margin j0 v S w ranks R+b)^r * survive ranks S w c j R

include lo hi keep in
theorem shift (tot : ∑ i,v i=1) (w : Path) (r : ℕ)
    (other : ∀ ys,Probe.later t ys ∉ R) (b : ℚ)
    {x : Leaves} (hx : x ∈ all (45-t)) :
    let y := chooseTree (45-t) (wire x)
    charge j0 v ranks S w c j r (R ∪ family t (paths y)) (b + blocked y) =
    charge j0 v ranks S w c j r (R ∪ family t (paths x)) (b + blocked x) := by
  have h := hold (w:=w) v ranks c j lo hi keep R hx
  have g := (chosen hx).1
  dsimp only [charge]
  rw [marginShift v ranks lo hi keep R j0 tot w other g,
    marginShift v ranks lo hi keep R j0 tot w other hx,h.1,h.2]
  ring
#print axioms shift
end Tree
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
