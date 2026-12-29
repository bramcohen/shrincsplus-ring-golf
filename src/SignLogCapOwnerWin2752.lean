import SignLogCapGate2752
import SignHT0Return
import SignLogOwnerFinish2752
import SignLogOwnerLayout2752

/-! See docs/reduction/SignLogCapOwnerWin2752.md. -/
namespace Alias29.U2752.SignerLog.Scan.TargetStages.OwnerPass
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (query count)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback (Veto Done Resume)
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
open Issue (Prefix ownerStop haltRun packedState)
open Issue.Opening (Typed log_layout tail_code packed_fetch)
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2200000

variable {ι : Type} {h : Hash} {s : MachineState} {b : ℕ}
    {c : Fin (newCT 0)} {f : ι → Ans} {xs : List ι}
    {I : MachineState → ℕ → List ι → Prop}

def Ordered (h : Hash) (c : Fin (newCT 0)) (f : ι → Ans)
    (I : MachineState → ℕ → List ι → Prop) : Prop :=
  ∀ s b x xs, I s b (x::xs) →
    ∃ u v tree i j left, Prefix image h ownerStop s u i ∧ Prefix image h ownerStop u v j ∧
      i+j+left ≤ b ∧ (u.getMem 0x18f8).toNat = (s.getMem 0x18f8).toNat ∧
      (u.getMem 0x18f0).toNat = c.val ∧ (x::xs).length ≤ (count u).toNat ∧
      ¬ Veto u ∧ h (query u) = f x ∧ Done tree u v (h (query u)) ∧
      (v.getReg .x10 = 1 → Typed v) ∧ (Resume tree u v → I v left xs)

theorem typed_win (order : Ordered h c f I) (init : I s b xs)
    (small : (s.getMem 0x18f8).toNat < 14)
    (win : lost (strictHit c) (matchOffer c) f xs (14-(s.getMem 0x18f8).toNat) = false) :
    ∃ t k, Prefix image h ownerStop s t k ∧ k ≤ b ∧ Typed t := by
  induction xs generalizing s b with
  | nil => simp [lost] at win
  | cons x xs ih =>
    obtain ⟨u,v,tree,i,j,left,first,second,cost,pad,carry,size,clear,answer,done,hit,next⟩ :=
      order s b x xs init
    rw [← pad] at win
    have step := LogCap.Gate.owner (f := f) (x := x) (xs := xs) c carry (pad.trans_lt small) win
    rw [← answer] at step
    cases done.exit with
    | stop four _ =>
      rcases step with yes | ⟨no,_⟩
      · exact absurd (four.symm.trans yes) (by decide)
      · exact absurd (four.symm.trans no) (by decide)
    | last no empty _ =>
      rcases step with yes | ⟨_,nonempty,_⟩
      · exact absurd (no.symm.trans yes) (by decide)
      rw [List.length_cons] at size
      have le : (1 : BitVec 32) ≤ count u := by
        change 1 ≤ (count u).toNat
        omega
      have eq := congrArg BitVec.toNat empty
      rw [BitVec.toNat_sub_of_le le,show (1 : BitVec 32).toNat = 1 from rfl,
        show (0 : BitVec 32).toNat = 0 from rfl] at eq
      cases xs with
      | nil => exact absurd rfl nonempty
      | cons => rw [List.length_cons] at size; omega
    | veto _ bad _ => exact absurd bad clear
    | select _ _ back _ => exact ⟨v,_,first.trans second,by omega,hit back.2⟩
    | resume no _ go =>
      rcases step with yes | ⟨_,_,room,rest⟩
      · exact absurd (no.symm.trans yes) (by decide)
      obtain ⟨t,k,tail,le,ok⟩ := ih (next go) (by rw [done.pad]; exact room)
        (by rw [done.pad]; exact rest)
      exact ⟨t,_,(first.trans second).trans tail,by omega,ok⟩

def Prepared (h : Hash) (c : Fin (newCT 0)) (f : ι → Ans) (xs : List ι)
    (s : MachineState) : Prop :=
  ∃ I b, Ordered h c f I ∧ I s b xs ∧ b+84845 ≤ CYCLE_LIMIT

theorem Prepared.issued_of_win (ready : Prepared h c f xs s)
    (pad : (s.getMem 0x18f8).toNat = 0) (win : lost (strictHit c) (matchOffer c) f xs 14 = false) :
    issued (haltRun h s).1 = true := by
  obtain ⟨I,b,order,init,limit⟩ := ready
  obtain ⟨t,k,path,le,good⟩ := typed_win order init (by omega) (by rw [pad]; exact win)
  obtain ⟨z,eq,_⟩ := Typed.end_at log_layout tail_code good path (by omega)
  have model : (haltRun h s).1 = packedState z := eq
  rw [model,issued,packed_fetch tail_code z]
  rfl

end Alias29.U2752.SignerLog.Scan.TargetStages.OwnerPass
