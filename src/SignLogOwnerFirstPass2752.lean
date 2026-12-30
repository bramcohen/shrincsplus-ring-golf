import SignLogOwnerGate2752
import SignLogOwnerOutcome2752
import SignLogOwnerTyped2752

/-! See docs/reduction/SignLogOwnerFirstPass2752.md. -/
namespace Alias29.U2752.LogCap.OwnerPass
open ShrincsGolf RiscvZkvm.Rv64 OracleComp
open Alias29.Contest.SaltWire (Salt)
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Uniform2752.CountScreen (newCT)
open Uniform2752.GiveUp.DirectRows (strictHit matchOffer)
open Uniform2752.Digest (Place)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer (Tree query)
open Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback (Veto Done Resume status)
open SignerLog (image)
open SignerLog.Scan.TargetStages (owner ownerStart issued)
open SignerLog.Scan.TargetStages.Issue (Prefix ownerStop packedState haltRun)
open SignerLog.Scan.TargetStages.Issue.Opening (Typed log_layout tail_code packed_fetch)
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2200000

def Ordered {ι : Type} (h : Hash) (l : Tree) (c : Fin (newCT 0)) (f : ι → Ans)
    (I : MachineState → ℕ → List ι → Prop) : Prop :=
  ∀ s b x xs, I s b (x::xs) → pad s < 14 → Wins c f (x::xs) s → ∃ u t i j left,
    Prefix image h ownerStop s u i ∧ i + left ≤ b ∧
    pad u = pad s ∧ slots u = slots s ∧
    (u.getMem 0x18f0).toNat = c.val ∧ h (query u) = f x ∧
    (status u (h (query u)) = 1 → ¬ Veto u) ∧
    Prefix image h ownerStop u t j ∧ j ≤ 12265 ∧ Alias29.U2752.Signer.Scan.Stores.OwnerOffer.Callback.Done l u t (h (query u)) ∧
    (t.getReg .x10 = 1 → Typed t) ∧ (Resume l u t → I t left xs)

variable {ι : Type} {c : Fin (newCT 0)} {f : ι → Ans} {xs : List ι}
    {s v : MachineState} {h : Hash} {l : Tree} {I : MachineState → ℕ → List ι → Prop}
    {b n : ℕ} {p : Place} {r : Salt} {a : BitVec 256} {target : ℕ}

theorem Ordered.run (order : Ordered h l c f I) (init : I s b xs)
    (small : pad s < 14) (size : xs.length ≤ slots s) (win : Wins c f xs s) :
    ∃ t k, Prefix image h ownerStop s t k ∧ k ≤ b + 12265*xs.length ∧ Typed t := by
  induction xs generalizing s b with
  | nil => simp [Wins,lost] at win
  | cons x xs ih =>
    obtain ⟨u,t,i,j,left,pre,work,eq,credit,carry,answer,safe,path,cost,done,typed,next⟩ :=
      order s b x xs init small win
    have ok : Wins c f (x::xs) u := by unfold Wins; rw [eq]; exact win
    have hit := winning done carry (eq.trans_lt small) safe (by rw [credit]; exact size) answer ok
    rw [List.length_cons]
    rcases hit with yes|⟨go,cap,room,rest⟩
    · exact ⟨t,_,pre.trans path,by omega,typed yes⟩
    obtain ⟨z,k,tail,bound,finish⟩ := ih (next go) room cap rest
    exact ⟨z,_,(pre.trans path).trans tail,by omega,finish⟩

theorem Ordered.loss (order : Ordered h l c f I) (init : I s b xs)
    (start : Prefix image h ownerStop (ownerStart v r a p target) s n)
    (zero : pad s = 0) (size : xs.length ≤ slots s)
    (room : n + b + 12265*xs.length + 84845 ≤ CYCLE_LIMIT)
    (miss : (evalWithAnswerFn h (owner v r a p target)).2 = none) :
    lost (strictHit c) (matchOffer c) f xs 14 = true := by
  by_contra no
  have win : Wins c f xs s := by
    rw [Wins,zero,Nat.sub_zero]
    exact Bool.eq_false_iff.mpr no
  obtain ⟨t,k,path,bound,typed⟩ := order.run init (by omega) size win
  obtain ⟨z,eq,_⟩ := Typed.end_at log_layout tail_code typed (start.trans path) (by omega)
  have model : (haltRun h (ownerStart v r a p target)).1 = packedState z := eq
  unfold owner at miss
  rw [evalWithAnswerFn_bind,evalWithAnswerFn_pure] at miss
  change (if issued (haltRun h (ownerStart v r a p target)).1 then some () else none) = none at miss
  rw [model,issued,packed_fetch tail_code z] at miss
  exact absurd miss (by change ¬ (some () = (none : Option Unit)); decide)

theorem first_pass_room (work : n+b ≤ 700000000) (credit : xs.length ≤ 1150000) :
    n+b+12265*xs.length+84845 ≤ CYCLE_LIMIT := by
  apply le_trans _ (show 14804834845 ≤ CYCLE_LIMIT by decide +kernel)
  omega

#print axioms Ordered.run
#print axioms Ordered.loss
#print axioms first_pass_room
end Alias29.U2752.LogCap.OwnerPass
