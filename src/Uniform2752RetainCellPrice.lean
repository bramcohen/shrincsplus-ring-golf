import Uniform2752RetainStructure

/-! The installed menu price of one terminal cell, written as an aggregate of `response` over the
five assignment groups (`CellBound` for `jointTable`).
No sign assumption on the menu coefficients is needed: off the support `p ≤ C` the expansion is 0,
and `response` carries its own `max 0`. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

open Tight.Bulk.Joint2752 (jointTable)

/-- Total recent weight that an assignment list can carry. -/
def recentMass : List Assignment.Block → ℕ
  | [] => 0
  | c::cs => c.n*c.recent + recentMass cs

theorem aggregate_mono_on (cs : List Assignment.Block) (hc : ∀ b ∈ cs, 0 ≤ b.u)
    (B : ℕ) (hB : recentMass cs ≤ B) (f g : Assignment.Eval)
    (h : ∀ i k, k ≤ B → f i k ≤ g i k) :
    Assignment.aggregate cs f ≤ Assignment.aggregate cs g := by
  induction cs generalizing f g B with
  | nil => exact h 0 0 (Nat.zero_le _)
  | cons c cs ih =>
    simp only [Assignment.aggregate, Assignment.category]
    apply sum_le_sum
    intro i hi
    have hi' : i ≤ c.n := Nat.lt_succ_iff.mp (mem_range.mp hi)
    have hm : i*c.recent ≤ c.n*c.recent := Nat.mul_le_mul_right c.recent hi'
    simp only [recentMass] at hB
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (hc c (by simp)) _)
    refine ih (fun t ht => hc t (by simp [ht])) (B - i*c.recent) (by omega) _ _ ?_
    intro k l hl
    exact h _ _ (by omega)

theorem collapse (N : ℕ) (S : Finset ℕ) (p : ℕ) (E : ℕ → ℚ) :
    (∑ a ∈ range (N+1), ∑ y ∈ S, if p = a then E y else 0) =
      if p ≤ N then ∑ y ∈ S, E y else 0 := by
  rw [sum_comm]
  by_cases hp : p ≤ N <;> simp [sum_ite_eq, hp, Nat.lt_succ_iff]

/-- One masked term of the installed kernel, as an aggregate. -/
theorem term_aggregate (ctx : PhysicalSum.ChainRim.Context) (s a y : ℕ) (w : ℕ → ℚ) :
    w a * PhysicalSum.ChainRim.Temperature.cost ctx s a y =
      Assignment.aggregate ctx.blocks (fun p k => if p = a then
        w p * ((((p.factorial * ctx.extra.descFactorial s : ℕ) : ℚ)) *
          Signed.mix (PhysicalSum.ChainRim.Temperature.sleepers (ctx.dark-(ctx.common+ctx.extra))
            (ctx.dark-(p+s)) (ctx.recent-k-s)) (PhysicalSum.ChainRim.price ctx.active) y)
        else 0) := by
  unfold PhysicalSum.ChainRim.Temperature.cost PhysicalSum.ChainRim.Temperature.kernel
  rw [← PhysicalSum.ChainRim.aggregateMul, ← PhysicalSum.ChainRim.aggregateMul]
  congr 1
  funext p k
  by_cases hp : p = a
  · subst hp
    simp
  · simp [hp]

theorem together_aggregate (ctx : PhysicalSum.ChainRim.Context) (q : ℕ) (P : ℕ → ℚ[X]) (T : ℕ → ℕ → ℚ[X]) :
    PhysicalSum.ChainRim.Temperature.together ctx q P T =
      Assignment.aggregate ctx.blocks (fun p k =>
        ∑ s ∈ range (ctx.extra+1), ∑ r ∈ range (q+1), ∑ a ∈ range (ctx.common+1),
          ∑ y ∈ range (q+1), if p = a then
            (P r * T s r).coeff ((q+1)*p+y) *
              ((((p.factorial * ctx.extra.descFactorial s : ℕ) : ℚ)) *
                Signed.mix (PhysicalSum.ChainRim.Temperature.sleepers
                  (ctx.dark-(ctx.common+ctx.extra)) (ctx.dark-(p+s)) (ctx.recent-k-s))
                  (PhysicalSum.ChainRim.price ctx.active) y)
          else 0) := by
  unfold PhysicalSum.ChainRim.Temperature.together PhysicalSum.ChainRim.maskedCost
  rw [← PhysicalSum.ChainRim.aggregateSum]
  refine sum_congr rfl fun s _ => ?_
  rw [← PhysicalSum.ChainRim.aggregateSum]
  refine sum_congr rfl fun r _ => ?_
  rw [← PhysicalSum.ChainRim.aggregateSum]
  refine sum_congr rfl fun a _ => ?_
  rw [← PhysicalSum.ChainRim.aggregateSum]
  refine sum_congr rfl fun y _ => ?_
  exact term_aggregate ctx s a y (fun p => (P r * T s r).coeff ((q+1)*p+y))

section Fields
variable (q : ℕ) (d : Fin 4) (s : Marked) (j n t r tag b c u w y x z h : ℕ)

theorem cell_common :
    (Adjusted.terminal q d s (s.step j n t r tag) n b c u w y x z h).ctx.common =
      q-(s.base.lit+n+b) := rfl
theorem cell_extra :
    (Adjusted.terminal q d s (s.step j n t r tag) n b c u w y x z h).ctx.extra =
      s.base.lit+n-j := rfl
theorem cell_dark :
    (Adjusted.terminal q d s (s.step j n t r tag) n b c u w y x z h).ctx.dark = q-c := rfl
theorem cell_recent :
    (Adjusted.terminal q d s (s.step j n t r tag) n b c u w y x z h).ctx.recent =
      q-c-(q-(s.base.lit+n+b))+(s.base.one-u) := rfl
theorem cell_active :
    (Adjusted.terminal q d s (s.step j n t r tag) n b c u w y x z h).ctx.active = c := rfl
theorem cell_limit :
    (Adjusted.terminal q d s (s.step j n t r tag) n b c u w y x z h).limit =
      if j+b ≤ 5 then j+b else min q (Wide.History2754.Draws.blockLimit (j+b)) := rfl

theorem cell_nonneg :
    ∀ e ∈ (Adjusted.terminal q d s (s.step j n t r tag) n b c u w y x z h).ctx.blocks, 0 ≤ e.u := by
  intro e he
  simp only [Adjusted.terminal, five, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl <;> norm_num

theorem cell_mass (hf : s.one-w ≤ s.base.one-u) :
    recentMass (Adjusted.terminal q d s (s.step j n t r tag) n b c u w y x z h).ctx.blocks ≤
      s.base.one-u := by
  simp only [Adjusted.terminal, five, recentMass, Marked.step, Counts.advance]
  omega

end Fields

theorem response_nonneg (q : ℕ) (d : Fin 4) (m v : Mask) (K j b c p l : ℕ) :
    0 ≤ response q d m v K j b c p l := by
  unfold response
  exact le_max_left _ _

/-- Worker 8's interface lemma: the installed joint price of one terminal cell is at most the
five-group aggregate of `response`. -/
theorem jointCell_le (k : Fin 3) (q : ℕ) (d : Fin 4) (s : Marked) (m : Mask)
    (j n t r y x tag : ℕ) (v : Mask) (c b u w z h : ℕ)
    (hj : j ≤ s.base.lit+n) (hc : c ≤ j+b) (hq : s.base.lit+n+b ≤ q)
    (hf : s.one-w ≤ s.base.one-u) :
    max 0 (jointTable k q d s m j n t r y x tag v c b u w z h) ≤
      Assignment.aggregate
        (Adjusted.terminal q d s (s.step j n t r tag) n b c u w y x z h).ctx.blocks
        (fun p hit => response q d m v (s.base.lit+n) j b c p (s.base.one-u-hit)) := by
  have hJ : jointTable k q d s m j n t r y x tag v c b u w z h =
      PhysicalSum.ChainRim.Temperature.menuCost sharedRaw.expand q d (s.base.lit+n) m v
        (Adjusted.terminal q d s (s.step j n t r tag) n b c u w y x z h) := rfl
  have nn := cell_nonneg q d s j n t r tag b c u w y x z h
  rw [hJ]
  unfold PhysicalSum.ChainRim.Temperature.menuCost
  simp only [together_aggregate]
  rw [PhysicalSum.ChainRim.aggregateSum]
  refine max_le (PhysicalSum.ChainRim.PackedRow.aggregateNN _ nn _
    (fun _ _ => response_nonneg ..)) ?_
  refine aggregate_mono_on _ nn (s.base.one-u) (cell_mass q d s j n t r tag b c u w y x z h hf)
    _ _ ?_
  intro p k hk
  simp only [cell_common, cell_extra, cell_dark, cell_recent, cell_active, cell_limit, collapse]
  have e1 : q-c-(q-(s.base.lit+n+b)+(s.base.lit+n-j)) = j+b-c := by omega
  have e2 : q-c-(q-(s.base.lit+n+b))+(s.base.one-u)-k =
      s.base.lit+n+b-c+(s.base.one-u-k) := by omega
  rw [e1, e2]
  by_cases hp : p ≤ q-(s.base.lit+n+b)
  · simp only [hp, if_true]
    unfold response
    exact le_max_right _ _
  · simp only [hp, if_false, sum_const_zero]
    exact response_nonneg ..

/-- `CellBound` holds for the installed joint table at every load. -/
theorem jointCellBound (k : Fin 3) (q : ℕ) (d : Fin 4) : CellBound q d (jointTable k q d) := by
  intro s _ m _ j n t r y x tag _ hj _ _ v c b u w z h
  intro K C a f T _ hc hq _ hf _
  exact jointCell_le k q d s m j n t r y x tag v c b u w z h hj hc hq hf

#print axioms jointCell_le
#print axioms jointCellBound

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
