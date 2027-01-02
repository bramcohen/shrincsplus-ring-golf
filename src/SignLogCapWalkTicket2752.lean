import SignLogCapWalkBudget2752

/-! One local window spends at most one kind of block allowance.
A tip ticket includes the final menu request. See LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open LogHeads.Bucket.Site.ChildInsert
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

inductive Ticket where
  | plain | pair | menu | offer

def Ticket.fee : Ticket → Nat → Budget
  | .plain, n => ⟨0,0,0,n⟩
  | .pair, n => ⟨1,0,0,n⟩
  | .menu, n => ⟨0,1,0,n⟩
  | .offer, n => ⟨0,0,1,n⟩

structure Spend (a cost b : Budget) : Prop where
  pair : cost.pairs + b.pairs ≤ a.pairs
  menu : cost.menus + b.menus ≤ a.menus
  offer : cost.offers + b.offers ≤ a.offers
  work : cost.ordinary + b.ordinary ≤ a.ordinary

variable {a b cost : Budget}

theorem Spend.blocks (p : Spend a cost b) : cost.blocks + b.blocks ≤ a.blocks := by
  obtain ⟨hp,hm,ho,_⟩ := p
  unfold Budget.blocks
  omega

def Budget.fuel (a : Budget) := a.blocks + a.ordinary

theorem Spend.decrease (p : Spend a cost b) (positive : 0 < cost.fuel) :
    b.fuel < a.fuel := by
  have := p.blocks
  have := p.work
  unfold Budget.fuel at *
  omega

theorem menu_window :
    6*8 + 1 = (Ticket.menu.fee 2630).blocks ∧
    4*(7+22+2*(12+9+2*(9+2+15)+11+4)+50) + 6*259 ≤ 2630 := by decide

theorem offer_windows :
    39+73+25+56 ≤ 206 ∧ 39+12200+25+56 ≤ 206+65536 := by decide

#print axioms Spend.blocks
#print axioms Spend.decrease
#print axioms menu_window
#print axioms offer_windows
end Alias29.U2752.LogCap.OwnerWalk
