import Uniform2754HighSourceJointLedger
import Uniform2754HighSourceEndpoint
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 22000

/-- Early quotes asked only on active cells, extended by the zero quote
    on the inactive ones. -/
def earlyAll (extra : Fin 3 → ℕ → ℚ)
    (early : ∀ k i, i < 98 → Active k (i+1) → EarlyQuote k (i+1) (extra k i))
    (k : Fin 3) (i : ℕ) (hi : i < 98) :
    EarlyQuote k (i+1) (if Active k (i+1) then extra k i else 0) :=
  if a : Active k (i+1) then
    ⟨(early k i hi a).complete, (early k i hi a).gap, (early k i hi a).omitted,
      by rw [if_pos a]; exact (early k i hi a).cover,
      (early k i hi a).fullOK, (early k i hi a).gapOK, (early k i hi a).skipOK⟩
  else
    ⟨0,0,0,
      by simp only [weighted,if_neg a,add_zero,le_refl],
      by positivity,by positivity,by positivity⟩

theorem jointAll (extra : Fin 3 → ℕ → ℚ)
    (early : ∀ k i, i < 98 → Active k (i+1) → EarlyQuote k (i+1) (extra k i))
    (joint : ∀ k i (h : i < 98) (a : Active k (i+1)),
      (early k i h a).complete ≤ reduced k.val (i+1) / (2:ℚ)^20) :
    ∀ k i (h : i < 98),
      (earlyAll extra early k i h).complete ≤ reduced k.val (i+1) / (2:ℚ)^20 := by
  intro k i h
  by_cases a : Active k (i+1)
  · unfold earlyAll
    rw [dif_pos a]
    exact joint k i h a
  · unfold earlyAll
    rw [dif_neg a]
    show (0:ℚ) ≤ _
    positivity

theorem lateAll (late : ∀ k e, AtEndpoint k e → EndpointQuote k e) :
    ∀ k e, e < 98 → LateBound k e := by
  intro k e _
  by_cases h : AtEndpoint k e
  · exact (groupLift k e).trans (late k e h)
  have zero : grouped k e = 0 := by
    apply sum_eq_zero
    intro i hi
    by_cases t : dest k (i+1) = e
    · have v : ¬Active k (i+1) := fun a => h ⟨i,mem_range.mp hi,a,t⟩
      simp only [if_pos t,weighted,if_neg v]
    exact if_neg t
  unfold LateBound
  rw [zero]
  positivity

theorem repricedActive (extra : Fin 3 → ℕ → ℚ)
    (early : ∀ k i, i < 98 → Active k (i+1) → EarlyQuote k (i+1) (extra k i))
    (joint : ∀ k i (h : i < 98) (a : Active k (i+1)),
      (early k i h a).complete ≤ reduced k.val (i+1) / (2:ℚ)^20)
    (late : ∀ k e, AtEndpoint k e → EndpointQuote k e)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, if Active k (i+1) then extra k i else 0) ≤ correction) :
    largeBill (during deepRate) ≤ 1361/10^6 :=
  repriced (fun k i => if Active k (i+1) then extra k i else 0)
    (earlyAll extra early) (jointAll extra early joint) (lateAll late) corr

/-- The same reduction with the price bound abstracted. -/
theorem repricedActiveTable (B : ℚ) (extra : Fin 3 → ℕ → ℚ)
    (early : ∀ k i, i < 98 → Active k (i+1) → EarlyQuote k (i+1) (extra k i))
    (joint : ∀ k i (h : i < 98) (a : Active k (i+1)),
      (early k i h a).complete ≤ reduced k.val (i+1) / (2:ℚ)^20)
    (late : ∀ k e, AtEndpoint k e → EndpointQuote k e)
    (corr : (∑ k : Fin 3, ∑ i ∈ range 98, if Active k (i+1) then extra k i else 0) ≤ correction)
    (hB : (ticks:ℚ) / 2^20 + correction ≤ B) :
    largeBill (during deepRate) ≤ B/10^6 := by
  have corr' : (∑ k : Fin 3, ∑ i ∈ range 98,
      (fun k i => if Active k (i+1) then extra k i else 0) k i) ≤ correction := corr
  have joint' := jointAll extra early joint
  have late' := lateAll late
  rw [le_div_iff₀ (by norm_num : (0:ℚ)<10^6),mul_comm,billIdentity]
  refine le_trans ?_ hB
  refine le_trans ?_ (add_le_add_right corr' ((ticks:ℚ)/2^20))
  unfold ticks
  push_cast
  simp only [sum_div,←sum_add_distrib]
  apply sum_le_sum
  intro k _
  apply sum_le_sum
  intro i hi
  have l := late' k i (mem_range.mp hi)
  unfold LateBound at l
  let e := earlyAll extra early k i (mem_range.mp hi)
  have g : e.complete ≤ reduced k.val (i+1) / (2:ℚ)^20 := joint' k i (mem_range.mp hi)
  unfold current
  push_cast
  linarith only [e.cover,g,e.gapOK,e.skipOK,l]
#print axioms repricedActive
#print axioms repricedActiveTable
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
