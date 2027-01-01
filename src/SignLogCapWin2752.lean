import SignLogCapGate2752
import SignLogOfferLoop2752

/-! See docs/reduction/SignLogCapWin2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.Offers
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open Alias29.U2752.Signer.Scan
open Attached (Layer resultPC)
open Attached.Route.LowerCall (parent link Environment Stop End Again slots kept)
open Stores.UpperOffer (Pair regs count query)
open Stores.UpperOffer.Callback (status refusals Veto Completed)
open TargetStages (stop)
open TargetStages.Issue (Prefix TracePrefix)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {ι : Type} {l : Layer} {s t : MachineState} {h : Hash} {p : Place}
    {c : Fin (newCT (parent l).idx)} {f : ι → Ans} {x : ι} {xs : List ι}

def Wins {i : ℕ} (c : Fin (newCT i)) (f : ι → Ans) (xs : List ι) (s : MachineState) :=
  lost (strictHit c) (matchOffer c) f xs (14-pad s) = false

private theorem debit_slots (more : count s ≠ 0) (debit : count t = count s - 1) :
    slots t + 1 = slots s := by
  have le : 1 ≤ slots s := by
    apply Nat.pos_of_ne_zero
    intro e
    exact more (BitVec.eq_of_toNat_eq e)
  unfold Attached.Route.LowerCall.slots at le ⊢
  rw [debit,BitVec.toNat_sub_of_le (show (1 : BitVec 32) ≤ count s from le),
    show (1 : BitVec 32).toNat = 1 from rfl]
  omega

theorem winning (env : Environment l s) (start : Stop p l s)
    (pc : s.pc = (parent l).base) (good : ¬ Veto s)
    (carry : (s.getMem 0x18f0).toNat = c.val) (small : pad s < 14)
    (size : (x::xs).length ≤ slots s) (answer : h (query (parent l) s) = f x)
    (win : Wins c f (x::xs) s) :
    ∃ t k, Prefix image h (stop l) s t k ∧
      TracePrefix h (stop l) s t k [query (parent l) s] ∧ k ≤ 12244 ∧
      ((End p l s t ∧ t.getReg .x10 = 1) ∨
        (Again h l s t ∧ xs.length ≤ slots t ∧ pad t < 14 ∧ Wins c f xs t)) := by
  rw [List.length_cons] at size
  have more : count s ≠ 0 := by
    intro zero
    unfold Attached.Route.LowerCall.slots at size
    rw [zero,show (0 : BitVec 32).toNat = 0 from rfl] at size
    omega
  have pair := start.pair pc more
  obtain ⟨u,p0,q0,_,out⟩ := priced_enter h pc start.ctrl env.state more pair
  obtain ⟨v,j,b,body,d,cap,_,_⟩ := OfferPath.afterAnswer l out env.state
    (allCounts.tables env.tab (parent l))
  obtain ⟨p1,q1⟩ := body.run.sound h
  obtain ⟨t,k,p2,q2,last,result⟩ := decision_return h d env.link pair
  have steps := body.bound
  refine ⟨t,_,p0.trans (p1.trans p2),q0.trans (q1.trans q2),by omega,?_⟩
  have test := LogCap.Gate.upper (f := f) (x := x) (xs := xs) (parent l) c carry small win
  rw [← answer] at test
  rcases result with ⟨four,_⟩ | done
  · rcases test with yes | ⟨no,_⟩
    · exact absurd (four.symm.trans yes) (by decide)
    · exact absurd (four.symm.trans no) (by decide)
  have debit := debit_slots more done.debit
  cases done.exit with
  | stop four _ =>
    rcases test with yes | ⟨no,_⟩
    · exact absurd (four.symm.trans yes) (by decide)
    · exact absurd (four.symm.trans no) (by decide)
  | last no empty _ =>
    rcases test with yes | ⟨_,nonempty,_⟩
    · exact absurd (no.symm.trans yes) (by decide)
    have zero : slots t = 0 := by unfold Attached.Route.LowerCall.slots; rw [done.debit,empty] <;> rfl
    cases xs with
    | nil => exact absurd rfl nonempty
    | cons => rw [List.length_cons] at size; omega
  | veto _ bad _ => exact absurd bad good
  | select _ ok back _ =>
    obtain ⟨pairs,path⟩ := start.path pc more ok
    exact .inl ⟨⟨back.1.trans (link l),.inl back.2,done.base,kept done,
      fun _ => ⟨pairs,path.picked done back⟩⟩,back.2⟩
  | resume no avail go =>
    rcases test with yes | ⟨_,_,room,rest⟩
    · exact absurd (no.symm.trans yes) (by decide)
    refine .inr ⟨⟨done,go,done.debit.symm ▸ avail,pc⟩,by omega,?_,?_⟩
    · unfold pad
      rw [done.pad]
      exact room
    · unfold Wins pad
      rw [done.pad]
      exact rest

#print axioms debit_slots
#print axioms winning

end Alias29.U2752.SignerLog.Scan.Offers
