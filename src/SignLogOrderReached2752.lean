import SignLogOrders2752
import SignLogRowLocal2752

/-! See docs/reduction/SignLogOrderReached2752.md. -/
namespace Uniform2752.GiveUp.LogRows.Orders
open ShrincsGolf OracleComp RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Alias29.SearchCost (lost)
open Alias29.U2752.OfferClass (packet)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.SignRows (Stages)
open Uniform2752.Digest (Place)
open Uniform2752.CountScreen (data newCT)
open Uniform2752.Reuse.Mask (offers_lt)
open DirectRows (strictHit matchOffer)
open ShrincsGolfCandidate.Match (pr)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1600000

variable {D : Finset Query} {i : Fin 4} {p : Place} {b c : ℕ}
    {s : MachineState} {O Out : Type} {S : Salt → BitVec 256 → Stages O Out}
    {visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}

def LocalOrder (h : Header D i p b c) (s : MachineState) (n : ℕ)
    (u : D → Ans) (tape : Fin (2^25) → Ans) (F : Stages O Out) (t : Hash) : Prop :=
  ∃ (carry : Fin (newCT i.val)) (root : ((drawSplit h.draw).N → Ans) → Root),
    pr (fun z => ¬ (root z).Good i) ≤ (Uniform2753.CountScreen.Rates.loss i.val : ℝ) ∧
    ∀ v : R D i.val p → Ans, (root (((drawSplit h.draw).equiv v).1)).Good i →
      localFailure i p F (oracleAt s n u tape v) t →
      lost (strictHit carry) (matchOffer carry)
        (fun j => oracleAt s n u tape v (packet i.val b c (payload j)))
        ((root (((drawSplit h.draw).equiv v).1)).order i) 14 = true

theorem LocalOrder.toPriced {h : Header D i p b c} {n : ℕ} {u : D → Ans}
    {tape : Fin (2^25) → Ans} {F : Stages O Out} {t : Hash}
    (run : LocalOrder h s n u tape F t) :
    PricedInput h s n u tape
      (fun y => localFailure i p F (Refresh.prefixHash s n (y,tape)) t) := by
  obtain ⟨carry, root, small, simulation⟩ := run
  refine ⟨carry, fun z => ¬ (root z).Good i,
    fun z => ((root z).order i).take (data i.val).offers, ?_, ?_, small, ?_⟩
  · exact fun z ok => (root z).size i (of_not_not ok)
  · exact fun z ok => ((root z).unique i (of_not_not ok)).sublist (List.take_sublist _ _)
  · intro v ok bad
    exact failed_take _ _ _ _ _ _ (simulation v (of_not_not ok) bad)

def ReachedOrder (h : Header D i p b c) (s : MachineState)
    (S : Salt → BitVec 256 → Stages O Out) (n : ℕ) (x : RetryPrefix.Env D (2^25))
    (a : BitVec 256) (u : D → Ans) : Prop :=
  let tape := Function.update x.2 (Refresh.pos (2^25) n) a
  let F := fixedStages s S n u a
  let t := oracleAt (i := i) (p := p) s n u tape (fun _ => 0)
  Reached i p F t → LocalOrder h s n u tape F t

theorem ReachedOrder.input {h : Header D i p b c} {n : ℕ} {x : RetryPrefix.Env D (2^25)}
    {a : BitVec 256} {u : D → Ans} (work : ReachedOrder h s S n x a u) :
    LocalInput h s S n x a u :=
  fun reach => (work reach).toPriced

theorem priced_of_reached {h : Header D i p b c} {n : ℕ} {x : RetryPrefix.Env D (2^25)}
    {a : BitVec 256} {u : D → Ans} (work : ReachedOrder h s S n x a u)
    (r : Phys.ReplayFacts s visit S (C s D) (R D)) :
    PricedInput h s n u (Function.update x.2 (Refresh.pos (2^25) n) a)
      (failed s S n x a p i) :=
  work.input.priced r

end
end Uniform2752.GiveUp.LogRows.Orders
