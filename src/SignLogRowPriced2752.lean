import SignLogRowExecution2752
import SignLogLocations2752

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

def Header.fromPriced (h : Header D i p b c) (s : MachineState) (n : ℕ)
    (u : D → Ans) (tape : Fin (2^25) → Ans)
    (B : (D → Ans) → Prop) (carry : Fin (newCT i.val))
    (short : ((drawSplit h.draw).N → Ans) → Prop)
    (order : ((drawSplit h.draw).N → Ans) → List (Fin (2^256)))
    (size : ∀ z, ¬ short z → (order z).length = (data i.val).offers)
    (unique : ∀ z, ¬ short z → (order z).Nodup)
    (small : pr short ≤ (Uniform2753.CountScreen.Rates.loss i.val : ℝ))
    (simulation : ∀ v : R D i.val p → Ans, ¬ short (((drawSplit h.draw).equiv v).1) →
      B ((place (R D i.val p)).install u v) →
      lost (strictHit carry) (matchOffer carry)
        (fun j => Refresh.prefixHash s n ((place (R D i.val p)).install u v,tape)
          (packet i.val b c (payload j))) (order (((drawSplit h.draw).equiv v).1)) 14 = true) :
    FirstPass i.val (R D i.val p) (fun v => B ((place (R D i.val p)).install u v)) where
  sp := drawSplit h.draw
  short := short
  pairs z ok := listSeries _ (size z ok) (unique z ok)
  carry := carry
  first v ok bad := by
    have fail := simulation v ok bad
    rw [h.answer s n u tape v] at fail
    exact (refusal carry _ _ (size _ ok) (unique _ ok) 14).trans fail
  loss := ((pr_equiv (drawSplit h.draw).equiv (fun z => short z.1)).trans
    (pr_fst (Ω' := CarryPath.Table (2^256)) short)).le.trans small

def PricedInput (h : Header D i p b c) (s : MachineState) (n : ℕ)
    (u : D → Ans) (tape : Fin (2^25) → Ans)
    (B : (D → Ans) → Prop) : Prop :=
  ∃ (carry : Fin (newCT i.val)) (short : ((drawSplit h.draw).N → Ans) → Prop)
    (order : ((drawSplit h.draw).N → Ans) → List (Fin (2^256))),
    (∀ z, ¬ short z → (order z).length = (data i.val).offers) ∧
    (∀ z, ¬ short z → (order z).Nodup) ∧
    (pr short ≤ (Uniform2753.CountScreen.Rates.loss i.val : ℝ)) ∧
    ∀ v : R D i.val p → Ans, ¬ short (((drawSplit h.draw).equiv v).1) →
      B ((place (R D i.val p)).install u v) →
      Alias29.SearchCost.lost (strictHit carry) (matchOffer carry)
        (fun j => Refresh.prefixHash s n ((place (R D i.val p)).install u v,tape)
          (packet i.val b c (payload j))) (order (((drawSplit h.draw).equiv v).1)) 14 = true

def PricedInput.pass (h : Header D i p b c) (s : MachineState) (n : ℕ)
    (u : D → Ans) (tape : Fin (2^25) → Ans)
    (B : (D → Ans) → Prop) (d : PricedInput h s n u tape B) :
    FirstPass i.val (R D i.val p) (fun v => B ((place (R D i.val p)).install u v)) :=
  Classical.choice (by
    obtain ⟨carry,short,order,size,unique,small,simulation⟩ := d
    exact ⟨h.fromPriced s n u tape B carry short order size unique small simulation⟩)

variable {O Out : Type} {s : MachineState} {mark : Digest.Mark}
    {S : Salt → BitVec 256 → Stages O Out}
    {visit : Salt → BitVec 256 → Place → OracleComp HashSpec (Stage ⊕ Out)}
    {lost : OracleComp HashSpec Bool}

theorem Locations.rate_of_priced (loc : Locations s D S) (flags : DirectReplay.Flags visit S)
    (one : ∀ q : Query, q.1 = 0 → q ∈ D)
    (search : ∀ (n k : ℕ) (fs : History Place) (x : RetryPrefix.Env D (2^25)),
    ReadyPhys s mark visit (fun x => evalWithAnswerFn (extend D ∅ x.1) lost = false)
      (n+1) (k+1) fs x →
    ∀ a p, selectPhys mark fs a = some p →
    ∀ i : Fin 4, eligible fs p i → ∀ w : D → Ans,
      PricedInput (header (p := p) (i := i) (fun _ => one _ rfl)) s n
        (Refresh.paint (lockedRun s (C s D) (footPhys (C s D) (R D)) fs) x.1 w)
        (Function.update x.2 (Refresh.pos (2^25) n) a) (failed s S n x a p i)) :
    Rate s mark visit lost (C s D) (R D) := by
  apply RowInput.bound (S := S)
  apply loc.input flags
  intro n k fs x ready a p sel i active w
  exact (search n k fs x ready a p sel i active w).pass _ _ _ _ _ _

end
end Uniform2752.GiveUp.LogRows
