import Uniform2754ChainRepairPhysicalDistant
import Uniform2754ChainRepairPhysicalSettlement
import Uniform2754ChainRepairPhysicalPoolRule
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

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid
variable {D : Finset Seed} {c : Account}

def earliest (s : ℕ) : Lane → ℕ
  | .b => if s=36 then 36 else s+4
  | .c => s+8
  | .d => s+12
  | _ => s

def reserve (N : ℕ) (c : Account) (s : ℕ) (p : Lane) : ℚ :=
  if p=.none then settle N c false else price c (far c (earliest s p))

theorem discount (h : c.valid w 36 D) (g : Status) (plain : g=.pending ∨ g=.centered)
    (start : ∀ x∈D,(play x).site 36=w.site 36 ↔ g.live=true)
    (key : g.live=c.hot) :
    ∃ W, Flex.Input play w D g W ∧ W (!g.live) ≤ price c (far c 36) := by
  cases b : far c 36 with
  | false => exact deliver h g plain start key
  | true =>
    have age := due b
    cases c with
    | marked u M =>
      obtain ⟨lo,e⟩ := h
      change u.date+13≤36 at age
      rcases plain with rfl|rfl
      · refine ⟨_,Distant.input (M:=u.fee M true /3) ?_ e.endCost
          (fun x j q => Bool.false_ne_true ((start x j).mp q)),le_rfl⟩
        intro V t y low high sub dest
        exact e.later high sub dest (by omega)
      contradiction
    | ordinary C =>
      cases C with
      | gone i M =>
        change i≤36 ∧ Depart w D i M at h
        change i+12≤36 at age
        rcases plain with rfl|rfl
        · have base : (D.card:ℚ) ≤ M := sparseCount h.2.sparse
          refine ⟨_,Distant.input (M:=again i M/3) ?_ base
            (fun x j q => Bool.false_ne_true ((start x j).mp q)),le_rfl⟩
          intro V t y low high sub dest
          exact h.2.far sub high (by omega) (fun x hx z hz => (dest x hx).trans (dest z hz).symm)
        contradiction
      | _ => exact False.elim age

#print axioms discount
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

