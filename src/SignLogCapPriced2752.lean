import SignLogOrderReached2752
import SignLogCapPrefix2752

/-! See docs/reduction/SignLogCapPriced2752.md. -/
namespace Uniform2752.GiveUp.LogRows
open ShrincsGolf RiscvZkvm.Rv64
open Alias29.Shortage (Ans)
open Alias29.U2752.OfferClass (packet)
open Alias29.SearchCost (lost)
open DirectRows (strictHit matchOffer listSeries refusal)
open Uniform2752.CountScreen (data newCT)
open Uniform2752.CapRowBounds (Oold Ncap Lcap deltaCap enlargedShortCap CappedFirstPass)
open ShrincsGolfCandidate.Match (pr)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16000

variable {D : Finset Query} {i : Fin 4} {p : Digest.Place} {b c : ℕ}

def CapPriced (h : Header D i p b c) (s : MachineState) (n : ℕ)
    (u : D → Ans) (tape : Fin (2^25) → Ans) (B : (D → Ans) → Prop) : Prop :=
  let Z := (drawSplit h.draw).N → Ans
  ∃ (carry : Z → Fin (newCT i.val)) (short ovf extra : Z → Prop)
      (order : Z → List (Fin (2^256))),
    (∀ z, ¬ short z → ¬ ovf z → (order z).Nodup) ∧
    pr short ≤ (Lcap i.val : ℝ) ∧
    pr (fun z => ¬ short z ∧ ovf z) ≤ (deltaCap i.val : ℝ) ∧
    pr (fun z => ¬ short z ∧ ¬ ovf z ∧ extra z) ≤ (enlargedShortCap i.val : ℝ) ∧
    (∀ z, ¬ short z → ¬ ovf z → Oold i.val ≤ (order z).length) ∧
    (∀ z, ¬ short z → ¬ ovf z → ¬ extra z → Ncap i.val ≤ (order z).length) ∧
    ∀ v : R D i.val p → Ans,
      let z := ((drawSplit h.draw).equiv v).1
      ¬ short z → ¬ ovf z → B ((place (R D i.val p)).install u v) →
      lost (strictHit (carry z)) (matchOffer (carry z))
        (fun j => Refresh.prefixHash s n ((place (R D i.val p)).install u v,tape)
          (packet i.val b c (payload j))) (order z) 14 = true

variable {h : Header D i p b c} {s : MachineState} {n : ℕ} {u : D → Ans}
    {tape : Fin (2^25) → Ans} {B : (D → Ans) → Prop}

def CapPriced.pass (d : CapPriced h s n u tape B) :
    CappedFirstPass i.val (R D i.val p) (fun v => B ((place (R D i.val p)).install u v)) :=
  Classical.choice (by
    obtain ⟨carry,short,ovf,extra,order,nd,small,bucket,more,lo,hi,sim⟩ := d
    refine ⟨CappedFirstPass.ofUnit (drawSplit h.draw) short ovf extra (fun z => (order z).length)
      (fun z a f => listSeries _ rfl (nd z a f)) carry ?_ small bucket more lo hi⟩
    intro v a f bad
    have fail := sim v a f bad
    rw [h.answer s n u tape v] at fail
    exact (refusal (carry (((drawSplit h.draw).equiv v).1)) (fun j => BitVec.ofFin (((drawSplit h.draw).equiv v).2 j))
      _ rfl (nd (((drawSplit h.draw).equiv v).1) a f) 14).trans fail)

theorem cap_nonneg (i : Fin 4) :
    0 ≤ (Lcap i.val : ℝ) ∧ 0 ≤ (deltaCap i.val : ℝ) ∧ 0 ≤ (enlargedShortCap i.val : ℝ) := by
  have pos : 0 ≤ Lcap i.val ∧ 0 ≤ deltaCap i.val ∧ 0 ≤ enlargedShortCap i.val := by
    fin_cases i <;> decide +kernel
  exact ⟨Rat.cast_nonneg.mpr pos.1,Rat.cast_nonneg.mpr pos.2.1,Rat.cast_nonneg.mpr pos.2.2⟩

theorem PricedInput.capped (d : PricedInput h s n u tape B) (same : 2 ≤ i.val) :
    CapPriced h s n u tape B := by
  obtain ⟨carry,short,order,len,nd,small,sim⟩ := d
  have eq : Ncap i.val = Oold i.val := by
    have all : ∀ j : Fin 4, 2 ≤ j.val → Ncap j.val = Oold j.val := by decide +kernel
    exact all i same
  refine ⟨fun _ => carry,short,fun _ => False,fun _ => False,order,
    fun z a _ => nd z a,small.trans (Rat.cast_le.mpr (CapRowBounds.loss_le_Lcap _ i.isLt)),
    ?_,?_,fun z a _ => (len z a).ge,?_,fun v a _ => sim v a⟩
  · simpa [pr] using (cap_nonneg i).2.1
  · simpa [pr] using (cap_nonneg i).2.2
  · intro z a _ _
    rw [eq]
    exact (len z a).ge

theorem cap_vacuous (none : ∀ v, ¬ B ((place (R D i.val p)).install u v)) :
    CapPriced h s n u tape B := by
  have bound : Oold i.val ≤ Ncap i.val ∧ Ncap i.val ≤ 2^256 ∧ 0 < newCT i.val := by
    fin_cases i <;> decide +kernel
  let emb := Fin.castLEEmb bound.2.1
  refine ⟨fun _ => ⟨0,bound.2.2⟩,fun _ => False,fun _ => False,fun _ => False,
    fun _ => List.ofFn emb,fun _ _ _ => List.nodup_ofFn.mpr emb.injective,
    ?_,?_,?_,?_,?_,fun v _ _ bad => (none v bad).elim⟩
  · simpa [pr] using (cap_nonneg i).1
  · simpa [pr] using (cap_nonneg i).2.1
  · simpa [pr] using (cap_nonneg i).2.2
  · intro z _ _
    rw [List.length_ofFn]
    exact bound.1
  · intro z _ _ _
    rw [List.length_ofFn]

end
end Uniform2752.GiveUp.LogRows
