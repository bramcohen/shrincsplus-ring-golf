import Uniform2754OrderedPhysicalRows

namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch

/-- Decimal exponents in endpoint order 29..77. A zero entry receives no allowance. -/
def exponents : ℕ → ℕ → List ℕ
  | 0,0 => [47,47,46,46,45,45,44,44,43,0,0,46,0,0,0,46,0,0,0,0,46,0,0,0,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 0,1 => [48,47,47,46,46,45,45,44,44,0,0,46,0,0,0,46,0,0,0,0,46,0,0,0,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 0,2 => [46,46,45,45,44,44,43,43,42,0,0,46,0,0,0,46,0,0,0,0,46,0,0,0,46,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]
  | 1,0 => [47,47,46,46,0,45,0,0,44,0,0,0,0,0,0,43,0,0,0,0,0,0,0,38,0,0,0,0,0,0,0,33,0,0,0,0,0,0,0,28,0,0,0,0,0,0,0,0,0]
  | 1,1 => [48,47,47,46,46,45,45,0,44,0,0,43,0,0,0,0,0,42,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,38,0,0,0,0,0]
  | 1,2 => [46,46,45,45,44,44,0,43,0,42,0,0,0,41,0,0,0,0,0,0,0,0,0,39,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,33]
  | _,_ => []

def epsilon (x : Row) : ℚ :=
  let e := (exponents x.1 x.2.1).getD (x.2.2-29) 0
  if e = 0 then 0 else 1 / 10^e

def starts : ℕ := 10 * 1941840
def partials (x : Row) : ℕ := (if x.1 = 0 then 4 else 3) * 661779072
def places (x : Row) : ℕ := starts + 8 * partials x

def skipProjection (x : Row) :=
  rowWeight x * (Load.unitCap (width x) * ((places x : ℚ) * epsilon x)) * 2^20

def SkipRounded : Prop := ∀ x ∈ EndTable.reserveCells, skipProjection x ≤ ticks x 1

variable (proj : Selector) (dropped : Omission) (x : Row)

def omissionEvent := selectedEvent (width x) (rows proj x)
  (fun z y (b : Bucket x.2.2) =>
    ¬ overflow (width x) (cuts z.1) y b ∧ dropped (width x) x.2.2 z.1 z.2 y b)

theorem skip_eq : bill proj x (skipped dropped) =
    rowWeight x * (Load.unitCap (width x) *
      avg (fun y => probability (omissionEvent proj dropped x y))) * 2^20 := by
  unfold omissionEvent
  rw [← jointCost,mul_sum,sum_mul]
  apply sum_congr rfl
  intro z hz
  rw [(dates_agree hz).1]
  rfl

/-- Each partial omission may use eight slots, one for each three-bit grant.
The cover is on the physical union across cells before expanding witnesses. -/
def SkipCover : Prop :=
  ∃ A : Fin (places x) → Ticket → Bucket x.2.2 → Prop,
    (∀ y b, omissionEvent proj dropped x y b → ∃ i, A i y b) ∧
    ∀ i, avg (fun y => probability (A i y)) ≤ epsilon x

theorem skip_estimate (h : SkipCover proj dropped x) :
    bill proj x (skipped dropped) ≤ skipProjection x := by
  obtain ⟨A,cover,each⟩ := h
  have hw : 0 ≤ rowWeight x := by
    unfold rowWeight Link.cellWeight
    split <;> exact weightBy_nonneg _ _ _
  rw [skip_eq]
  apply mul_le_mul_of_nonneg_right _ (by norm_num : (0:ℚ) ≤ 2^20)
  apply mul_le_mul_of_nonneg_left _ hw
  apply mul_le_mul_of_nonneg_left _ (Load.capPos _)
  have bound (y : Ticket) : probability (omissionEvent proj dropped x y) ≤
      ∑ i, probability (A i y) := by
    refine bucketUnion _ univ (fun i => A i y) _ ?_ (fun _ _ => le_rfl)
    intro b hb
    obtain ⟨i,hi⟩ := cover y b hb
    exact ⟨i,mem_univ _,hi⟩
  refine le_trans (avgMono bound) ?_
  rw [avgSeries]
  refine le_trans (sum_le_sum (fun i _ => each i)) ?_
  simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,le_refl]

theorem skip_of_cover (table : SkipRounded)
    (h : ∀ r ∈ EndTable.reserveCells, rowWeight r ≠ 0 → SkipCover proj dropped r) :
    SkipBound proj dropped := by
  intro r hr
  by_cases hz : rowWeight r = 0
  · rw [skip_eq,hz,zero_mul,zero_mul]
    exact Nat.cast_nonneg _
  exact (skip_estimate proj dropped r (h r hr hz)).trans (table r hr)

#print axioms skip_eq
#print axioms skip_estimate
#print axioms skip_of_cover
end
end Uniform2754.PriceBridge.OrderedReserve
