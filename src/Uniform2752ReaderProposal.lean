import Uniform2752ReaderIncidence

/-! Recover a physical bid before the balance check. A classifier that
depends on the history and release flags only can leave all decisions
about affordable linked terminals to the policy itself. -/
namespace Uniform2754.Compiler.Tape.ReaderService
open ShrincsGolf
open Uniform2754.Menu (Answer Label)
open Uniform2754.Menu.Transport.QueueSite
open Uniform2754.Menu.Transport.QueueSite.Layout
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Outer.Joint.ExtMeter Outer.Joint.ExtMeterB
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 10000
attribute [local irreducible] frame
variable {sz : Sizes} {K : Type}

abbrev Proposal (sz : Sizes) (K : Type) :=
  History sz → (K × Coord → Bool) → Query → Bid

def silentBid (row : Fin 14) : Bid := ⟨row, true, fun _ => False⟩

theorem guard_silent (row : Fin 14) : guarded (silentBid row) = blank row := by
  unfold guarded silentBid blank
  split <;> rfl

def proposed (j : Query) (c : Proposal sz K) : Snapshot sz K → Bid
  | none => silentBid 11
  | some ((.ask r _, es), rel) =>
    if (frame r).isSome then silentBid 0
    else if r = j then silentBid 6
    else if (cached r es).isSome then silentBid 0
    else c es rel r
  | some ((.sign _ _, _), _) => silentBid 0
  | some ((.done _, _), _) => silentBid 0

theorem act_proposed (j : Query) (c : Proposal sz K) (e : ℕ) (s : Snapshot sz K)
    (fit : (proposed j c s).rate.k ≤ e+1) :
    act j (fun _ => c) e s = guarded (proposed j c s) := by
  rcases s with _ | ⟨⟨pg, es⟩, rel⟩
  · exact (guard_silent 11).symm
  cases pg with
  | done | sign => exact (guard_silent 0).symm
  | ask r k =>
    rw [proposed] at fit ⊢
    rw [act]
    split_ifs at fit ⊢ <;> simp_all only [guard_silent, not_true_eq_false]

end
end Uniform2754.Compiler.Tape.ReaderService
