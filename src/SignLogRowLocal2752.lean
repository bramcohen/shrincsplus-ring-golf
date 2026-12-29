import SignLogRowPriced2752
import SignLogRowReached2752

namespace Uniform2752.GiveUp.LogRows
open ShrincsGolf ShrincsGolf.Riscv OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire
open Alias29.Shortage (Ans)
open Alias29.U2752.SignerLog (sub)
open Uniform2754.Calls.Digest (Stage)
open Uniform2752.Loop (History)
open Uniform2752.SignRows (Stages Within)
open Uniform2752.Digest (Place)
open Uniform2752.Reuse.Mask (FirstPass)
open DirectRows (eligible)
open Phys (ReplayFacts ReadyPhys footPhys selectPhys liftD)
open Alias29.SearchCost (lost)
open Alias29.U2752.OfferClass (packet)
open DirectRows (strictHit matchOffer)
open Uniform2752.CountScreen (data newCT)
open DirectRows (listSeries refusal)
open ShrincsGolfCandidate.Match (pr_equiv pr_fst)
open Uniform2752.Reuse.Mask (FirstPass)
open ShrincsGolfCandidate.Match (pr)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 1400000

variable {D : Finset Query} {i : Fin 4} {p : Digest.Place} {b c : ℕ}

private theorem carry_pos (i : Fin 4) : 0 < newCT i.val := by
  fin_cases i <;> decide +kernel

private theorem loss_nonneg (i : Fin 4) :
    0 ≤ (Uniform2753.CountScreen.Rates.loss i.val : ℝ) := by
  fin_cases i <;> norm_num [Uniform2753.CountScreen.Rates.loss]

variable {O Out : Type} {s : MachineState} {mark : Digest.Mark}
    {S : Salt → BitVec 256 → Stages O Out}
    {visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    {lost : OracleComp HashSpec Bool}


def LocalInput (h : Header D i p b c) (s : MachineState)
    (S : Salt → BitVec 256 → Stages O Out) (n : ℕ) (x : RetryPrefix.Env D (2^25))
    (a : BitVec 256) (u : D → Ans) : Prop :=
  let tape := Function.update x.2 (Refresh.pos (2^25) n) a
  let F := fixedStages s S n u a
  let ref := oracleAt (i := i) (p := p) s n u tape (fun _ => 0)
  Reached i p F ref → PricedInput h s n u tape
    (fun y => localFailure i p F (Refresh.prefixHash s n (y,tape)) ref)

theorem LocalInput.priced {h : Header D i p b c} {n : ℕ} {x : RetryPrefix.Env D (2^25)}
    {a : BitVec 256} {u : D → Ans} (e : LocalInput h s S n x a u)
    (r : ReplayFacts s visit S (C s D) (R D)) :
    PricedInput h s n u (Function.update x.2 (Refresh.pos (2^25) n) a)
      (failed s S n x a p i) := by
  let tape := Function.update x.2 (Refresh.pos (2^25) n) a
  let ref : R D i.val p → Ans := fun _ => 0
  by_cases act : Reached i p (fixedStages s S n u a) (oracleAt s n u tape ref)
  · obtain ⟨carry,short,order,len,nd,small,sim⟩ := e act
    refine ⟨carry,short,order,len,nd,small,fun v ok bad => ?_⟩
    exact sim v ok (failed_local r n x a u v ref bad).2
  · let emb := Fin.castLEEmb (Reuse.Mask.offers_lt i.val).le
    refine ⟨⟨0,carry_pos i⟩,fun _ => False,fun _ => List.ofFn emb,
      fun _ _ => List.length_ofFn,fun _ _ => List.nodup_ofFn.mpr emb.injective,?_,?_⟩
    · simpa [pr] using loss_nonneg i
    · intro v _ bad
      exact (act (failed_local r n x a u v ref bad).1).elim

theorem Locations.rate_of_local (loc : Locations s D S) (flags : DirectReplay.Flags visit S)
    (one : ∀ q : Query, q.1 = 0 → q ∈ D)
    (search : ∀ (n k : ℕ) (fs : History Place) (x : RetryPrefix.Env D (2^25)),
    ReadyPhys s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, selectPhys mark fs a = some p →
    ∀ i : Fin 4, eligible fs p i → ∀ w : D → Ans,
      LocalInput (header (p := p) (i := i) (fun _ => one _ rfl)) s S n x a
        (Refresh.paint (lockedRun s (C s D) (footPhys (C s D) (R D)) fs) x.1 w)) :
    Rate s mark visit lost (C s D) (R D) := by
  apply loc.rate_of_priced flags one
  intro n k fs x ready a p sel i active w
  exact (search n k fs x ready a p sel i active w).priced (loc.replay flags)

end
end Uniform2752.GiveUp.LogRows
