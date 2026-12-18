import Uniform2754OrdinaryHistorySlot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
open Contacts Cover PhysicalRanks Finset Paired Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {g : H → Status}
variable {q z u : ℕ} {key : X → Fin u} {M : H → ℚ} {T : ℕ → ℕ → ℚ}

/-- The policy can depend on the history, the actual run and the rank row.
    It must be chosen before the physical assignment is summed. -/
abbrev Policy (H : Type) [Fintype H] [DecidableEq H] (q z : ℕ) :=
  (H → Status) → ∀ (r : H → Run) (x : Row H 8), Menu q z r x

def simple (H : Type) [Fintype H] [DecidableEq H] (q z : ℕ) : Policy H q z :=
  fun _ => fractional q z

def cheaper (u : ℕ) (T : ℕ → ℕ → ℚ) (policy : Policy H q z) : Policy H q z :=
  fun g r x =>
    let v := plainAfter g 8 r (fun _ => true)
    if charge u T v (policy g r x) ≤ charge u T v (grant q z r x)
    then policy g r x else grant q z r x

def rowPrice (u : ℕ) (T : ℕ → ℕ → ℚ) (policy : Policy H q z)
    (g : H → Status) (r : H → Run) (x : Row H 8) :=
  charge u T (plainAfter g 8 r (fun _ => true)) (policy g r x)

theorem avgNN (u : ℕ) (T : ℕ → ℕ → ℚ) (policy : Policy H q z)
    (g : H → Status) (r : H → Run) : 0 ≤ avg (rowPrice u T policy g r) :=
  div_nonneg (sum_nonneg fun _ _ => le_max_left ..) (Nat.cast_nonneg _)

theorem paid [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    (hp : ∀ j,∀ x ∈ S j,((p x).site 0).val < u)
    (old : ∀ j,Paired.History p key w (S j) 8 (M j) (g j))
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h)
    (policy : Policy H q z) :
    (∑ a ∈ Fintype.piFinset S,portion (p ∘ a) w 8 q z * finalValue w (p ∘ a)) ≤
      (∏ j,M j)*totalFee u 8 g (fun r => avg (rowPrice u T policy g r)) := by
  refine allRuns hu hw (by decide : 8<11) hp old
    (fun a => portion a w 8 q z * finalValue w a) _ (fun _ =>
      mul_nonneg (portionNN ..) (finalNN ..)) (fun _ _ => avgNN ..) ?_
  intro r _ V N sub ne model next
  exact funded hu hw old sub ne model (m:=fun _ => true) next cap (policy g r)

def cost (u : ℕ) (T : ℕ → ℕ → ℚ) (policy : Policy H q z) : Amount H :=
  value12 u defer (rowPrice u T policy)

theorem costNN (u : ℕ) (T : ℕ → ℕ → ℚ) (policy : Policy H q z)
    (g : H → Status) (r : H → Choice) : 0 ≤ cost u T policy g r :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => Paired.costPos ..) (avgNN ..)

theorem bridge [DecidableEq X] (hu : Width u) (hw : (w.site 0).val < u)
    {n : ℕ} (hq : n ≤ q) (v : Wave.valid q z)
    (cap : ∀ k h,k+h ≤ n → table8 k h ≤ T k h)
    (policy : Policy (Fin n) q z) (d : Fin 4) :
    Bridge p key w 7 defer (suffixMean n 7 d w) (cost u T policy) := by
  intro S M g hp old r V N sub ne model nx
  refine le_trans ?_ (paid hu hw (fun j x hx => hp j x (sub j hx)) nx (by simpa using cap) policy)
  exact sum_le_sum fun _ _ => twelve (by simpa using hq) v (by decide : (7:Fin 11).val ≤ 7)

#print axioms bridge
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754
