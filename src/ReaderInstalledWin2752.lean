import SignLogOwnerGate2752

/-! See ReaderInstalledProducer2752 §44. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback (status refusals)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

variable {ι : Type} {f : ι → Ans} {x : ι} {xs : List ι} {s : MachineState}

theorem reversePlay {G A : Ans → Bool} {d e : Prop} [Decidable d] [Decidable e]
    {r : BitVec 64} (small : r.toNat < 14)
    (gate : (A (f x) = true ↔ d) ∧ (G (f x) = true ↔ d ∧ e))
    (step :
      let code : BitVec 64 := if d then
        if e then 1 else if (r+1).toNat < 14 then 0 else 4
        else 0
      let next := if d ∧ ¬ e then r+1 else r
      code = 1 ∨ (code = 0 ∧ lost G A f xs (14-next.toNat) = false)) :
    lost G A f (x::xs) (14-r.toNat) = false := by
  have inc : (r+1).toNat = r.toNat+1 := by
    rw [BitVec.toNat_add,show (1 : BitVec 64).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  have budget : 14-r.toNat = 14-(r+1).toNat+1 := by omega
  rw [budget,lost]
  simp only [gate.1,gate.2]
  dsimp only at step
  by_cases yes : d
  · by_cases ok : e
    · exact if_pos ⟨yes,ok⟩
    rw [if_neg (fun a => ok a.2),if_pos yes]
    rw [if_pos yes,if_neg ok,if_pos (And.intro yes ok)] at step
    rcases step with hit|tail
    · split at hit <;> exact absurd hit (by decide)
    · exact tail.2
  · rw [if_neg (fun a => yes a.1),if_neg yes,← budget]
    rw [if_neg yes,if_neg (fun a => yes a.1)] at step
    exact (step.resolve_left (by decide)).2

theorem winOfStatus (c : Fin (newCT 0))
    (carry : (s.getMem 0x18f0).toNat = c.val) (small : pad s < 14)
    (step : status s (f x) = 1 ∨
      (status s (f x) = 0 ∧
        lost (strictHit c) (matchOffer c) f xs (14-(refusals s (f x)).toNat) = false)) :
    Wins c f (x::xs) s := by
  have a := Gate.tests (by decide) c (f x)
  dsimp only at a
  rw [← carry] at a
  exact reversePlay (f := f) (x := x) (xs := xs) (r := s.getMem 0x18f8) small a step

#print axioms reversePlay
#print axioms winOfStatus
end Alias29.U2752.LogCap.OwnerPass
