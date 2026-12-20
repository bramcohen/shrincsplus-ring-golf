import Uniform2754HighSourceOrderedEventOrdSourceAssigned
import Uniform2754HighSourceOrderedEventOrdBillLinked

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Bill

def clock (j q : ℕ) (k : Fin 3) (b : Fin 11) : Code.Clock :=
  ⟨j,b.val,7-k.val-4*b.val,q⟩

theorem charge_column (c : Code.Clock) (charges d : ℕ)
    (h0 : chargeTest 0 (Code.field charges 96 0))
    (hc : chargeTest c.q (Code.field charges 96 (c.q-28))) :
    chargeTest (chargeQ c d) (Code.field charges 96 (c.column d)) := by
  unfold chargeQ Code.Clock.column
  by_cases h : d+1 < c.skip
  · rw [if_pos h,if_pos h]
    exact h0
  rw [if_neg h,if_neg h]
  exact hc

theorem witness (f : Bill.Fields) (hd : f.D = 2^48)
    {charges : ℕ} (plans : Code.Plans charges) (ha : Code.Plans.Audited plans)
    (j : ℕ) (p : Phase) (k : Fin 3) (b : Fin 11)
    (r : Code.Assignment) (v : ℕ → Fin 4 → ℕ) (depth : ℕ)
    (hv : ∀ i < f.m, Targets (clock j f.q k b) (r.site i) (v i))
    (h0 : chargeTest 0 (Code.field charges 96 0))
    (hc : chargeTest f.q (Code.field charges 96 (f.q-28)))
    (he : r.failures (clock j f.q k b) f plans = 0)
    (t T : ℕ) (limit : ℕ → ℕ)
    (hp : f.p = phaseCode p) (hq : 29 ≤ f.q) (hu : f.q ≤ 53) (hm : f.m ≤ 8)
    (hf : 0 < f.F) (ht : 0 < t) (hT : 0 < T)
    (hpr : Profile (Raw.representative b.val) (Raw.skip k b) f.p f.q f.m t f.R f.words)
    (hok : f.defects t limit = 0)
    {u : ℕ → ℚ} (hn : ∀ i ≤ 16, 0 ≤ u i) (hi : ∀ i < 16, u i ≤ u (i+1))
    (hle : ∀ i ≤ 16, u i ≤ (f.tail i : ℚ)/T) :
    ((window (clock j f.q k b) r.site v f.m depth).row p
      (ratio (fun d => f.fees d.val) f.F)).Checked k b f.q f.m
      (fun i => (limit i : ℚ)/T) u ∧ (∀ i < 16, limit i ≤ limit (i+1)) := by
  have hD : 0 < f.D := by rw [hd]; decide
  refine f.linked p k b t T limit _ hp hq hm hD hf ht hT hpr ?_ ?_ hok hn hi hle
  · refine assigned f hd plans ha _ r v depth hv ?_ ?_ he t T (liftWords f.words) limit hD
    · intro d _
      by_cases h : d+1 < 7-k.val-4*b.val <;> simp [Code.Clock.column,clock,h]
      omega
    exact fun d _ => charge_column (clock j f.q k b) charges d h0 hc
  simpa only [window,List.length_ofFn] using hm

#print axioms witness
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
