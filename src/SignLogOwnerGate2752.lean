import SignLogCapGate2752
import SignOwnerReturned

/-! See docs/reduction/SignLogOwnerFirstPass2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree count query)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback (Veto Done Resume status)
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

def slots (s : MachineState) := (count s).toNat
def pad (s : MachineState) := (s.getMem 0x18f8).toNat
def Wins {ι : Type} (c : Fin (newCT 0)) (f : ι → Ans) (xs : List ι) (s : MachineState) :=
  lost (strictHit c) (matchOffer c) f xs (14-pad s) = false

variable {ι : Type} {c : Fin (newCT 0)} {f : ι → Ans} {x : ι} {xs : List ι}
    {s t : MachineState} {h : Hash} {l : Tree}

theorem debit (done : Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback.Done l s t (h (query s))) (size : (x::xs).length ≤ slots s) :
    slots t + 1 = slots s := by
  rw [List.length_cons] at size
  have one : 1 ≤ slots s := by omega
  unfold slots at one ⊢
  rw [done.debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ count s from one),
    show (1 : BitVec 32).toNat = 1 from rfl]
  omega

theorem winning (done : Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback.Done l s t (h (query s)))
    (carry : (s.getMem 0x18f0).toNat = c.val) (small : pad s < 14)
    (safe : status s (h (query s)) = 1 → ¬ Veto s)
    (size : (x::xs).length ≤ slots s) (answer : h (query s) = f x)
    (win : Wins c f (x::xs) s) :
    t.getReg .x10 = 1 ∨ (Resume l s t ∧ xs.length ≤ slots t ∧ pad t < 14 ∧ Wins c f xs t) := by
  have test := Gate.owner (f := f) (x := x) (xs := xs) c carry small win
  rw [← answer] at test
  rcases test with yes|⟨no,ne,room,rest⟩
  · exact .inl (done.selected_iff.mpr ⟨yes,safe yes⟩)
  have dec := debit done size
  rw [List.length_cons] at size
  have more : count s - 1 ≠ 0 := by
    intro empty
    have zero : slots t = 0 := by unfold slots; rw [done.debit,empty] <;> rfl
    cases xs with
    | nil => exact ne rfl
    | cons => rw [List.length_cons] at size; omega
  refine .inr ⟨?_,by omega,?_,?_⟩
  · cases done.exit with
    | stop four _ => exact absurd (four.symm.trans no) (by decide)
    | last _ empty _ => exact absurd empty more
    | resume _ _ go => exact go
    | veto yes _ _ => exact absurd (yes.symm.trans no) (by decide)
    | select yes _ _ _ => exact absurd (yes.symm.trans no) (by decide)
  · rw [pad,done.pad]
    exact room
  · rw [Wins,pad,done.pad]
    exact rest

#print axioms debit
#print axioms winning
end Alias29.U2752.LogCap.OwnerPass
