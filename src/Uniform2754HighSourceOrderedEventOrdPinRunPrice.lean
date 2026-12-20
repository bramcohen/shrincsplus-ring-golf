import Uniform2754HighSourceOrderedEventOrdPinRunClosed

/-! A forced site has unit price. The directed bond is paid whenever
both ends are occupied. No charge changes when a run is separated. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.RunCover
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {α : Type} [DecidableEq α]
variable (D : Finset α) (d : α → α) (b r : α → ℝ)

def price (U S : Finset α) : ℝ :=
  ∏ i ∈ S, (if d i ∈ S then b i else 1) * (if i ∈ U then 1 else r i)

def options (U : Finset α) : Finset (Finset α) :=
  D.powerset.filter fun S => U ⊆ S ∧ paired d S

def runs (U : Finset α) := (options D d U).filter (whole d)

def cost (U : Finset α) := ∑ S ∈ options D d U, price d b r U S

def singleRun (U : Finset α) := ∑ S ∈ runs D d U, price d b r U S

variable {D d b r} {U S V : Finset α}

theorem price_nonneg (hb : ∀ i, 0 ≤ b i) (hr : ∀ i, 0 ≤ r i) :
    0 ≤ price d b r U S := by
  apply prod_nonneg
  intro i _
  apply mul_nonneg
  · split
    · exact hb i
    · exact zero_le_one
  · split
    · exact zero_le_one
    · exact hr i

theorem price_split (b r : α → ℝ) (U : Finset α) (hl : linked d S V) (hs : V ⊆ S) :
    price d b r U S =
    price d b r (U ∩ V) V * price d b r (U \ (U ∩ V)) (S \ V) := by
  have hd (x : α) (hx : x ∈ V) : d x ∈ S ↔ d x ∈ V :=
    ⟨fun h => (hl _ (hs hx) h).mp hx,fun h => hs h⟩
  have ht (x : α) (hx : x ∈ S \ V) : d x ∈ S ↔ d x ∈ S \ V :=
    ⟨fun h => (hl.diff _ (mem_sdiff.mp hx).1 h).mp hx,fun h => (mem_sdiff.mp h).1⟩
  unfold price
  rw [← prod_sdiff hs,mul_comm]
  congr 1
  · refine prod_congr rfl fun i hi => ?_
    simp only [hd i hi,mem_inter,hi,and_true]
  · refine prod_congr rfl fun i hi => ?_
    simp only [ht i hi]
    simp [mem_sdiff, (mem_sdiff.mp hi).2]

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.RunCover
