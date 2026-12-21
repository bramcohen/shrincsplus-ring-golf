import Uniform2754OrderedAssignedPrice
import Uniform2754OrderedEmptySwitch
import Uniform2754OrderedRetainedGrid
namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch

open Paired.Forest.Single Paired.Forest.Single.Prefix
open Contacts Paths Paired.Forest Paired.Forest.Single.Native Partial Paired Paired.Cut
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Short2755.Primary.RootGame.Alias29.Reentry.Cover (Tile)

variable {n j B : ℕ} {k : Fin 3} {m : Fin 9} {S : Schedule}
    {z : Core k} {A : Fin n → Finset (Core k)} {s : Ranks (Fin n)}
    {x : Ticket} {b : Bucket n}
open Return.OrbitBill

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
variable {g : List Tile} {d : ℕ}

open Continuing

variable {T : Fin n → Finset (Core k)} {M : Fin n → ℚ}
    {st : Fin n → Paired.Status} {date : Fin n → ℤ} {inner : Fin n}


namespace Conditional



open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Account.Offers
  (assignmentFits assignedPrice)
open Reentry.Partial.Ordered

def assignmentBudget (n : ℕ) (p : Fin 44) (B : ℕ) (m : Fin 9)
    (V : (Fin n → Paired.Status) → ℚ) :=
  ∀ st : Fin n → Paired.Status,
    (∀ a,∀ u i rad paid,st a=.released u i rad paid → i<4 ∧ 4*u+i ≤ p.val ∧ Available rad i paid) →
    ∃ R : ∀ g : List Tile,(Fin g.length ↪ Fin n) → ℚ,
      (∀ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span p.val) (m.val+3),
        ∀ f,0 ≤ R g f ∧ ∀ i : Fin g.length,i.val=g.length-1 →
          assignmentFits f i st p.val (4*B-(p.val+1)) (unusedCredit st f * R g f)) ∧
      (∑ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span p.val) (m.val+3),
        ∑ f,markers (p.val+1) (4*B-(p.val+1)) st g f * R g f) ≤ V st

theorem assignmentBudget.retained {p : Fin 44} {V : (Fin n → Paired.Status) → ℚ}
    (h : assignmentBudget n p B m V) (lo : 26 ≤ p.val) (hi : 4*B ≤ 32)
    (first : p.val+1 ≤ 4*B) (late : 4*B ≤ p.val+1+3) (small : m.val < 8) :
    retainedBudget k n p B m V := by
  intro z ranks U M st dates inner packet
  obtain ⟨R,bills,limit⟩ := h st (fun a u i rad paid eq =>
    by
    obtain ⟨l,t,av,_⟩ := (packet.stage a).freed u i rad paid eq
    exact ⟨l,t,av⟩)
  let x : Ticket := Classical.arbitrary Ticket
  refine ⟨x,R,?_,limit⟩
  intro shape hg f
  obtain ⟨nn,fit⟩ := bills shape hg f
  refine ⟨nn,?_⟩
  intro last atLast
  by_cases one : (Fintype.piFinset (tickets (pinSets p.val z U shape f))).Nonempty
  · have route := List.mem_toFinset.mp hg
    obtain ⟨len,legal⟩ := Cover.route_bounds (min_le_left _ _) route
    have edge := (Cover.rightTile (min_le_left _ _) route last).mpr (by omega)
    have sizeBound := (legal _ (List.get_mem shape last)).1
    refine assignedPrice (lag:=4*B-(p.val+1)) f last packet one (by omega) lo hi (by omega) ?_
      (by omega) edge ranks x (fit last atLast)
    intro i ne
    have bound := legal _ (List.get_mem shape i)
    refine ⟨by omega,lt_of_le_of_ne bound.2.2 ?_⟩
    intro eq
    have final := (Cover.rightTile (min_le_left _ _) route i).mp eq
    exact ne (Fin.ext (by omega))
  rw [emptySwitch _ _ _ _ _ _ _ _ one]
  exact mul_nonneg (prod_nonneg fun _ _ => by split <;> positivity) nn
#print axioms assignmentBudget.retained
end Conditional
end
end Uniform2754.PriceBridge.OrderedReserve
