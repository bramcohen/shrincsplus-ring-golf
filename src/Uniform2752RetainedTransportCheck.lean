import Uniform2752LargeFirstReadTransportSpec
import Uniform2752InteriorBandTransportCheckG

/-! A Boolean check of `Board.TransportSpec e j b` and its soundness.

`wireCost` is the reference transport of the wire rows. By `transport_le_fast`
on the certified Pareto tables `FN` and `FG`, it is at most `fast`, so
`fastBill` bounds `wireBill`. `specOk` tests every ordinary, arrival and guard
inequality with `fastBill` in place of `wireBill`.
docs/reduction/RetainedTransportCheck2752.md records the exact Python check of
the same inequalities. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
open Retained Uniform2752InteriorBandTransport
set_option autoImplicit false

namespace Board

def tables (g : Bool) : Fast :=
  if g then Uniform2752InteriorBandTransportCheckG.FG else Uniform2752InteriorBandTransportCheck.FN

theorem tables_cert (g : Bool) : Certified (tables g) g := by
  cases g
  · exact Uniform2752InteriorBandTransportCheck.certN
  · exact Uniform2752InteriorBandTransportCheckG.certG

def fastBill (e j : ℕ) (b : Bool) (s l f : ℕ) (g : Bool) : ℚ :=
  Retained.Local.basicPrice 32 29 s + (Retained.Local.exitPrice 32 e s g : ℚ) +
    nearReserve b j g s + rootRate b j g s + (fast (tables g) g (wireRows e j b s l f) : ℚ) / 2^25

theorem wireBill_le (e j : ℕ) (b : Bool) (s l f : ℕ) (g : Bool) :
    wireBill e j b s l f g ≤ fastBill e j b s l f g := by
  unfold wireBill fastBill wireCost
  have h := transport_le_fast (tables_cert g) (wireRows e j b s l f)
  have h' : ((transport g (wireRows e j b s l f) : ℕ) : ℚ) / 2^25 ≤
      ((fast (tables g) g (wireRows e j b s l f) : ℕ) : ℚ) / 2^25 :=
    div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)
  linarith

/-- All inequalities of `TransportSpec e j b`, with `fastBill`. -/
def specOk (e j : ℕ) (b : Bool) : Bool :=
  ((List.range 40).all fun t =>
    decide (fastBill e j b (t+6) ((t+6)/4) 7 false ≤ (Recorded.dated e j b (t+6) : ℚ) / 32)) &&
  ((List.range 38).all fun t => (List.finRange 4).all fun i =>
    decide (fastBill e j b (t+6) ((t+6)/4) (2*i.val+1) false ≤
      ((Recorded.price e j b).arrive i (t+6) : ℚ) / 32)) &&
  ([false, true].all fun up =>
    decide (fastBill e j b 44 11 (if up then 7 else 3) true ≤
      ((Recorded.price e j b).guard up : ℚ)))

theorem spec_of {e j : ℕ} {b : Bool} (h : specOk e j b = true) : TransportSpec e j b := by
  unfold specOk at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨ho, ha⟩, hg⟩ := h
  rw [List.all_eq_true] at ho ha hg
  refine ⟨fun s lo hi => ?_, fun s lo hi i => ?_, fun up => ?_⟩
  · have := of_decide_eq_true (ho (s-6) (List.mem_range.mpr (by omega)))
    rw [show s - 6 + 6 = s by omega] at this
    exact (wireBill_le ..).trans this
  · have h1 := ha (s-6) (List.mem_range.mpr (by omega))
    rw [List.all_eq_true] at h1
    have := of_decide_eq_true (h1 i (List.mem_finRange i))
    rw [show s - 6 + 6 = s by omega] at this
    exact (wireBill_le ..).trans this
  · have := of_decide_eq_true (hg up (by cases up <;> simp))
    exact (wireBill_le ..).trans this

/-- Every supported `(j, b)` with `j` in `js`, for one endpoint. -/
def triplesOk (e : ℕ) (js : List ℕ) : Bool :=
  js.all fun j => [false, true].all fun b => (b && decide (j < 4)) || specOk e j b

theorem spec_of_triples {e : ℕ} {js : List ℕ} (h : triplesOk e js = true) {j : ℕ} (hj : j ∈ js)
    {b : Bool} (hb : FirstCover.supported 1 j b) : TransportSpec e j b := by
  unfold triplesOk at h
  rw [List.all_eq_true] at h
  have h1 := h j hj
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1
  have hb' : (b && decide (j < 4)) = false := by
    unfold FirstCover.supported at hb
    cases b <;> simp_all <;> omega
  apply spec_of
  cases b
  · simpa [hb'] using h1.1
  · simpa [hb'] using h1.2

end Board
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover.Tariff
