import SignLogOfferLoop2752
import SignLogInstaller2752


/-! See docs/reduction/SignLogOfferLoop2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent link)
open Stores.UpperOffer (Tree Pair regs count code packetCode packet query answer Called Answered)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2000000

open Uniform2752.Digest (Place)
open Attached.Route.LowerCall (Safe Preserved Environment Stop End Again slots kept)
open Stores.UpperOffer.Callback (Back Completed Decision)
variable {l : Layer} {s t u : MachineState} {h : Hash} {p : Place}


open Stores.UpperOffer.Callback (drawn)


open LowerFrames (choose)
open Attached.Route (Report)
open Attached.Route.LowerCall (safe_saved)

def totalRecords (l : Layer) : Nat := choose l 98224 101520 101064
def squares (l : Layer) : Nat := choose l 162441248 108655362 144058636
def credit (l : Layer) : Nat := (PathWindow.portOffers l).toNat
def work (l : Layer) : Nat :=
  11 * (squares l - (LogHeap.capacity l 2)^2) + 5120 * LogHeap.capacity l 2 + 764 * totalRecords l + 8 * credit l
def blocks (l : Layer) : Nat := choose l 1296448 1293081 1530327
def ordinary (l : Layer) : Nat := choose l 618190368 600436712 664545366
def fuel (l : Layer) : Nat := 2 * totalRecords l + work l + 12244 * credit l

theorem ceilings (l : Layer) :
    0 < credit l ∧ 2 * totalRecords l + credit l = blocks l ∧
    work l + 198 * credit l + 14*65536 = ordinary l ∧ fuel l + 1000000 < CYCLE_LIMIT := by
  cases l <;> decide +kernel

/-- The initial heap has empty root-child buckets. See SignLogOfferSlack2752. -/
def initialCap (l : Layer) : Nat :=
  320 * totalRecords l + 11 * (squares l - (LogHeap.capacity l 2)^2) +
    2560 * LogHeap.capacity l 2

theorem initial_room (l : Layer) :
    40 + PathWindow.setupCost l + initialCap l +
      62 * (credit l + 1) + 12*320 + 2627 ≤ work l := by
  cases l <;> decide +kernel

#print axioms initial_room

theorem extra_safe (x : Word) (a : LogCap.extra x) : Safe x := by
  rcases a with (old|(rfl|rfl)|pack)|⟨i,hi,rfl⟩
  · exact safe_saved old
  · unfold Safe; decide
  · unfold Safe; decide
  · have := pack.bounds
    unfold Safe
    rcases this with lo|mid|hi
    · refine Or.inl ⟨by omega,?_⟩
      rintro rfl
      exact absurd lo.2 (by decide)
    · omega
    · omega
  · unfold Safe
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    omega

#print axioms extra_safe

def ResultAt (h : Hash) (p : Place) (l : Layer) (s : MachineState) :=
  ∃ t, Span h l s t (blocks l) (ordinary l) (fuel l) ∧ Report LogCap.extra p l s t

/-- The result retaining the full frame of the same traced endpoint. -/
def FramedResultAt (h : Hash) (p : Place) (l : Layer) (s : MachineState)
    (allowed : Query → Prop := fun _ => True) :=
  ∃ t, Span h l s t (blocks l) (ordinary l) (fuel l) allowed ∧ End p l s t

theorem FramedResultAt.toResultAt {allowed : Query → Prop}
    (result : FramedResultAt h p l s allowed) : ResultAt h p l s := by
  obtain ⟨t,span,done⟩ := result
  exact ⟨t,span.forget_permissions,done.report extra_safe⟩

variable {I : MachineState → Nat → Nat → Prop} {b o c d : Nat}

theorem supply_with_permissions {allowed : Query → Prop}
    (search : Search h p l I allowed) (first : Span h l s t b o (b+o) allowed)
    (offer_allowed : ∀ u, ∀ q ∈ offerCalls l u, allowed q)
    (frame : Preserved s t) (env : Environment l t) (slotsEq : slots t = credit l)
    (padEq : pad t = 0) (init : I t c d) (bc : b+c ≤ 2*totalRecords l) (od : o+d ≤ work l) :
    FramedResultAt h p l s allowed := by
  obtain ⟨pos,hb,ho,_⟩ := ceilings l
  obtain ⟨v,last,done⟩ := loop_with_permissions search offer_allowed init env (by omega) (by omega)
  refine ⟨v,(first.thenSpan last).weaken ?_ ?_ ?_,done.pre frame⟩
  · omega
  · unfold reserve
    rw [padEq]
    omega
  · unfold fuel
    omega

theorem supply_with_frame (search : Search h p l I) (first : Span h l s t b o (b+o))
    (frame : Preserved s t) (env : Environment l t) (slotsEq : slots t = credit l)
    (padEq : pad t = 0) (init : I t c d) (bc : b+c ≤ 2*totalRecords l) (od : o+d ≤ work l) :
    FramedResultAt h p l s :=
  supply_with_permissions search first (fun _ _ _ => trivial) frame env slotsEq padEq init bc od

theorem supply (search : Search h p l I) (first : Span h l s t b o (b+o))
    (frame : Preserved s t) (env : Environment l t) (slotsEq : slots t = credit l)
    (padEq : pad t = 0) (init : I t c d) (bc : b+c ≤ 2*totalRecords l) (od : o+d ≤ work l) :
    ResultAt h p l s :=
  (supply_with_frame search first frame env slotsEq padEq init bc od).toResultAt

#print axioms ceilings
#print axioms FramedResultAt.toResultAt
#print axioms supply_with_permissions
#print axioms supply_with_frame
#print axioms supply

end Alias29.U2752.SignerLog.Scan.Offers
