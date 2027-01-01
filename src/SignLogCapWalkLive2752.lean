import SignLogCapWalkEntry2752
import SignLogCapWalkPay2752
import SignLogCapWalkCursor2752

/-! Common live invariant and progress dispatch for arbitrary hash replies,
including incomplete requests, applied via walk_of_edges.
See docs/reduction/LogCapOwnerMeter2752.md. -/
namespace Alias29.U2752.LogCap.OwnerWalk
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open SignerLog (image)
open OwnerStart (Source Start Walk Retry Returned OwnerWithDecode owner)
open Signer.Scan.Attached.Route (height)
open Signer.Scan.Stores.OwnerOffer (Tree Pair count regs query Children)
open Signer.Scan.Stores.OwnerOffer.Callback (Resume Veto)
open SignerLog.Scan.TargetStages.Issue.Opening (SelectedReturn)
open Uniform2752.Digest (Mark Place)
open Uniform2752.Loop (History)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem Spend.mono {a a' cost b : Budget} (leP : a.pairs ≤ a'.pairs)
    (leM : a.menus ≤ a'.menus) (leO : a.offers ≤ a'.offers)
    (leW : a.ordinary ≤ a'.ordinary) (p : Spend a cost b) : Spend a' cost b :=
  ⟨p.pair.trans leP,p.menu.trans leM,p.offer.trans leO,p.work.trans leW⟩

theorem fuel_pos_pair (n : Nat) : 0 < (Ticket.pair.fee n).fuel := by
  simp only [Ticket.fee,Budget.fuel,Budget.blocks]
  omega

theorem fuel_pos_menu (n : Nat) : 0 < (Ticket.menu.fee n).fuel := by
  simp only [Ticket.fee,Budget.fuel,Budget.blocks]
  omega

theorem fuel_pos_plain {n : Nat} (pos : 0 < n) : 0 < (Ticket.plain.fee n).fuel := by
  simp only [Ticket.fee,Budget.fuel,Budget.blocks]
  omega

variable {z tree : MachineState} {h : Hash} {mark : Mark}
    {fs : History Place} {i j : Nat} {p : Place}

/-- Disjoint progress cases at a live cut of the owner walk, covering
terminal exits, direct misses, empty-debit exits, positive-debit offers,
internal pair productions, tip menu productions, and ordinary transitions
(including incomplete active descent steps). -/
inductive StepCase (z tree : MachineState) (h : Hash) (mark : Mark)
    (fs : History Place) (i j : Nat) (p : Place) (live : Live)
    (a : Budget) (u : MachineState) : Prop where
  | done (exit : Returned z tree h mark fs i j p u)
  | miss (l : Tree) (retry : Retry z tree h mark fs i j p u)
      (link : l.link = (height p).link) (stack : u.getReg .x2 = 0x18d0)
      (ctrl : u.getReg .x3 = 0x100000) (ra : u.getMem 0x100000 = l.link)
      (pc : u.pc = l.pc 55) (room : 3 ≤ a.ordinary)
  | empty (l : Tree) (retry : Retry z tree h mark fs i j p u)
      (link : l.link = (height p).link) (stack : u.getReg .x2 = 0x18d0)
      (ctrl : u.getReg .x3 = 0x100000) (ra : u.getMem 0x100000 = l.link)
      (pc : u.pc = l.base) (zero : count u = 0) (room : 5 ≤ a.ordinary)
  | offer (l : Tree) (retry : Retry z tree h mark fs i j p u)
      (link : l.link = (height p).link) (stack : u.getReg .x2 = 0x18d0)
      (ctrl : u.getReg .x3 = 0x100000) (ra : u.getMem 0x100000 = l.link)
      (pc : u.pc = l.base) (pair : Pair (regs u)) (tab : Signer.OfferZero.Table u)
      (more : count u ≠ 0) (small : pad u < 14)
      (balance : a.offers = (count u).toNat) (room : credit u ≤ a.ordinary)
      (selected : ∀ t, Signer.Scan.Stores.OwnerOffer.Callback.Done l u t (h (query u)) →
        ¬ Veto u → Signer.Scan.Stores.OwnerOffer.Callback.Back l t 1 →
        Children u (regs u) t → SelectedReturn t)
      (resume : ∀ t, Signer.Scan.Stores.OwnerOffer.Callback.Done l u t (h (query u)) →
        Resume l u t → Retry z tree h mark fs i j p t → pad t < 14 →
        (count t).toNat + 1 = (count u).toNat →
        offerCost u (h (query u)) + 56 + credit t = credit u →
        live (afterOffer a u (h (query u))) t)
  | pairProd (n : Nat) (b : Budget) (pay : Spend a (Ticket.pair.fee n) b)
      (run : FixedSegment image h (fun t => Returned z tree h mark fs i j p t ∨ live b t)
        u 1 n)
  | menuProd (n : Nat) (b : Budget) (pay : Spend a (Ticket.menu.fee n) b)
      (run : FixedSegment image h (fun t => Returned z tree h mark fs i j p t ∨ live b t)
        u 49 n)
  | plainStep (n : Nat) (b : Budget) (pos : 0 < n) (pay : Spend a (Ticket.plain.fee n) b)
      (run : FixedSegment image h (fun t => Returned z tree h mark fs i j p t ∨ live b t)
        u 0 n)

theorem edge_of_case {live : Live} {a : Budget} {u : MachineState}
    (step : StepCase z tree h mark fs i j p live a u) :
    Edge h (Returned z tree h mark fs i j p) live a u := by
  cases step with
  | done exit => exact .finish exit
  | miss _ retry link stack ctrl ra pc room =>
    exact miss_edge retry link stack ctrl ra pc room
  | empty _ retry link stack ctrl ra pc zero room =>
    exact empty_edge retry link stack ctrl ra pc zero room
  | offer _ retry link stack ctrl ra pc pair tab more small balance room selected resume =>
    exact paid_edge retry link stack ctrl ra pc pair tab more small balance room selected resume
  | pairProd n b pay run =>
    exact .step .pair n b pay (fuel_pos_pair n) run
  | menuProd n b pay run =>
    exact .step .menu n b pay (fuel_pos_menu n) run
  | plainStep n b pos pay run =>
    exact .step .plain n b pay (fuel_pos_plain pos) run

structure CommonLive (z tree : MachineState) (h : Hash) (mark : Mark)
    (fs : History Place) (i j : Nat) (p : Place) (t : MachineState) : Prop where
  inv : Live
  initial : inv (budget (height p).value.toNat) t
  progress : ∀ a u, inv a u → StepCase z tree h mark fs i j p inv a u

theorem walk_of_common_live
    (supply : ∀ fs p s t, Source z tree h mark fs i j p s →
      Start z tree h mark fs i j p s t → CommonLive z tree h mark fs i j p t) :
    Walk z tree h mark i j := by
  apply walk_of_edges
  intro fs p s t source start
  obtain ⟨inv,init,prog⟩ := supply fs p s t source start
  exact ⟨inv,init,fun a u hu => edge_of_case (prog a u hu)⟩

theorem owner_of_common_live
    (supply : ∀ fs p s t, Source z tree h mark fs i j p s →
      Start z tree h mark fs i j p s t → CommonLive z tree h mark fs i j p t) :
    OwnerWithDecode z tree h mark i j :=
  owner (walk_of_common_live supply)

#print axioms Spend.mono
#print axioms fuel_pos_pair
#print axioms fuel_pos_menu
#print axioms fuel_pos_plain
#print axioms edge_of_case
#print axioms walk_of_common_live
#print axioms owner_of_common_live
end Alias29.U2752.LogCap.OwnerWalk
