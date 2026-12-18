import Uniform2754ChainRepairPhysicalGrouped
import Uniform2754ChainRepairPhysicalStampSafe
import Uniform2754ChainRepairPhysicalRoster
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

namespace Coins.Account.Colors
open Rolling
variable {I : Type} [DecidableEq I] {o : I → Operation} {p a y : I → Lane}
    {last : Bool}

open Wide.Repair.Hybrid

variable {g q f : ℕ} {M : Policies} {z : Lanes n} {b : Bin n}

def Body.sheet (g s : ℕ) (y : Body n) := stamps s g y.mask y.row
def Bin.sheet (g s : ℕ) (b : Bin n) := splitMarks b.M (b.Y.sheet g s)

def reserveA (z : Lanes n) (run : Fin n → Run) := find z .a \ participants run

theorem oneVisit (ok : b.available g q f s M z) (i) :
    cell i (participants b.Y.run) + (Hybrid.stamped i (b.sheet g s)).length ≤ 1 := by
  obtain ⟨u,_,h,rfl⟩ := ok
  rw [Bin.sheet,splitRead]
  exact stampSafe h.2.2.1 i

theorem fromPool (ok : b.available g q f s M z) (i v)
    (h : v∈Hybrid.stamped i (b.sheet g s)) :
    i∈if v.now then reserveA z b.Y.run else find z .b := by
  have t := oneVisit ok i
  have short : Hybrid.stamped i (b.sheet g s)=[v] := by
    generalize Hybrid.stamped i (b.sheet g s)=l at h t ⊢
    cases l with
    | nil => contradiction
    | cons w ws =>
      simp only [List.length_cons] at t
      have e : ws=[] := List.length_eq_zero_iff.mp (by omega)
      subst ws
      simp at h; rw [h]
  rw [short] at t
  have dark : b.Y.run i=.dark := by
    by_contra ne
    simp [Hybrid.cell,participants,ne] at t
  obtain ⟨u,rfl,_,rfl⟩ := ok
  change u.run i=.dark at dark
  rw [Bin.sheet,splitRead,Body.sheet,stamped_eq] at short
  change u.visits g s i=[v] at short
  change i ∈ if v.now then reserveA (u.source g s) u.run else find (u.source g s) .b
  by_cases e : v.now <;>
    simp [e,find,reserveA,participants,Leg.source,earlier,Leg.kinds,view,dark,short,
      Operation.advances]

theorem named (ok : b.available g q f s M z) :
    names (b.sheet g s) ∈ labelings (reserveA z b.Y.run) (find z .b) (stType (b.sheet g s)) :=
  roster _ _ _ (fun i => by have := oneVisit ok i; omega) (fromPool ok)
#print axioms named
end Coins.Account.Colors
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

