import Uniform2754ChainRimWarmPure
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.Temperature
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open Wide.History2754.Draws Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


open Polynomial ChainRim.PackedRow



def bill (c : Cell) (q : ℕ) (d : Fin 4) (m v : Mask) (s : Selection) :=
  run c.ctx q c.limit c.withheldCount c.debits d m v s

def Check (q : ℕ) (d : Fin 4) (m : Mask) (s : Selection) (f : Mask → ℚ) (c : Cell) :=
  ∀ v,bill c q d m v s ≤ max 0 (f v)
def together (ctx : Context) (q : ℕ) (p : ℕ → ℚ[X]) (t : ℕ → ℕ → ℚ[X]) :=
  ∑ s ∈ range (ctx.extra+1), ∑ r ∈ range (q+1),
    maskedCost q ctx.common (Temperature.cost ctx s)
      (p r*t s r)

theorem regionPrice (ctx : Context) (b : Region) (q : ℕ) (x : Menu) (v : Cards)
    (lim : ctx.common+ctx.extra ≤ q) :
    together ctx q (fun r => earlyPart ctx b q r x) (fun s r => latePart ctx b q s r v) =
      if b.left x.2.length ∧ b.right v.length then listPrice ctx x.1 v x.2 else 0 := by
  by_cases h : b.left x.2.length ∧ x.2.length ≤ q ∧ availableCards x.1
  case neg =>
    have e : (fun r => earlyPart ctx b q r x) = fun _ => 0 := by
      funext r; simp [earlyPart,h]
    rw [e]
    simp only [together,zero_mul,maskedCost,coeff_zero,sum_const_zero]
    split
    case isFalse => rfl
    rename_i a
    unfold listPrice
    dsimp only
    split
    case isFalse => rfl
    rename_i t
    have l : ctx.common < x.2.length := by
      have := a.1
      have := t.1
      have n : ¬x.2.length ≤ q := fun u => h ⟨a.1,u,t.1⟩
      omega
    simp [evaluate,feasible,not_le.mpr l]
  by_cases j : b.right v.length ∧ v.length ≤ q ∧ availableCards v
  case neg =>
    have e : (fun s r => latePart ctx b q s r v) = fun _ _ => 0 := by
      funext s r; simp [latePart,j]
    rw [e]
    simp only [together,mul_zero,maskedCost,coeff_zero,zero_mul,sum_const_zero]
    split
    case isFalse => rfl
    rename_i a
    unfold listPrice
    dsimp only
    split
    case isFalse => rfl
    rename_i t
    have l : ctx.common + ctx.extra < v.length := by
      have n : ¬v.length ≤ q := fun u => j ⟨a.2,u,t.2⟩
      omega
    simp [evaluate,feasible,not_le.mpr l]
  have a : earlyK ctx.load x.2.length b.padding = earlyK ctx.load x.2.length v.length := by
    have hl := h.1
    have hr := j.1
    cases b <;> simp [Region.left,Region.right,Region.padding,earlyK] at hl hr ⊢ <;>
      (first | omega | split_ifs <;> omega)
  have z : lateK ctx.load b.padding v.length = lateK ctx.load x.2.length v.length := by
    have hl := h.1
    have hr := j.1
    cases b <;> simp [Region.left,Region.right,Region.padding,lateK] at hl hr ⊢ <;>
      (first | omega | split_ifs <;> omega)
  have e : finalRates ctx b.padding v.length v = finalRates ctx x.2.length v.length v := by
    cases v <;> simp only [finalRates,z]
  simp only [if_pos (And.intro h.1 j.1),listPrice,if_pos (And.intro h.2.2 j.2.2),
    together,earlyPart,latePart,if_pos h,if_pos j,a,e]
  have eq : ∀ s, Temperature.cost ctx s =
      kernel (ctx.dark-(ctx.common+ctx.extra)) s ctx.extra ctx.dark ctx.recent ctx.active ctx.blocks :=
    fun _ => rfl
  simpa only [one_mul,eq] using (laneProduct q x.2.length v.length ctx.common ctx.extra
    ctx.dark ctx.recent ctx.active ctx.blocks
    (Assignment.coeff (x.2.map (padded (earlyK ctx.load x.2.length v.length))))
    (duplex (finalRates ctx x.2.length v.length v)) 1 1 lim h.2.1).symm

theorem splitRegions (ctx : Context) (q : ℕ) (x : Menu) (v : Cards)
    (lim : ctx.common+ctx.extra ≤ q) :
    listPrice ctx x.1 v x.2 =
      ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
        together ctx q (fun r => earlyPart ctx b q r x) (fun s r => latePart ctx b q s r v) := by
  simp_rw [regionPrice ctx _ q x v lim]
  simp [Region.left,Region.right]
  split_ifs <;> first | rfl | omega | simp_all

variable {f : Quote Menu} {g : Quote Cards}

theorem trackedTogether (ctx : Context) (b : Region) (q : ℕ)
    (hf : FiniteQuote f) (hg : FiniteQuote g)
    (p : ℕ → ℚ[X]) (t : ℕ → ℕ → ℚ[X])
    (tp : ∀ r, Tracks f (earlyPart ctx b q r) (p r))
    (tt : ∀ s r, Tracks g (latePart ctx b q s r) (t s r)) :
    f (fun x => g (fun v => together ctx q
      (fun r => earlyPart ctx b q r x) (fun s r => latePart ctx b q s r v))) =
      together ctx q p t := by
  unfold together
  simp_rw [trackSum hg,trackSum hf]
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro r _
  exact combined hf hg (tp r) (tt s r) _ _ _

theorem allMenus (ctx : Context) (q : ℕ) (lim : ctx.common+ctx.extra ≤ q)
    (hf : FiniteQuote f) (hg : FiniteQuote g)
    (p : Region → ℕ → ℚ[X]) (t : Region → ℕ → ℕ → ℚ[X])
    (tp : ∀ b r, Tracks f (earlyPart ctx b q r) (p b r))
    (tt : ∀ b s r, Tracks g (latePart ctx b q s r) (t b s r)) :
    f (fun x => g (fun v => listPrice ctx x.1 v x.2)) =
      ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,together ctx q (p b) (t b) := by
  simp_rw [splitRegions ctx q _ _ lim,trackSum hg,trackSum hf]
  exact sum_congr rfl fun b _ => trackedTogether ctx b q hf hg _ _ (tp b) (tt b)
theorem billMenus (c : Cell) (q : ℕ) (d : Fin 4) (m v : Mask) (s : Selection)
    (lim : c.ctx.common+c.ctx.extra ≤ q)
    (p : Region → ℕ → ℚ[X]) (t : Region → ℕ → ℕ → ℚ[X])
    (tp : ∀ b r, Tracks (PackedRow.earlyQuote q c.withheldCount c.debits d m s) (earlyPart c.ctx b q r) (p b r))
    (tt : ∀ b a r, Tracks (PackedRow.lateQuote q c.ctx.load c.limit v s) (latePart c.ctx b q a r) (t b a r)) :
    bill c q d m v s =
      ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,together c.ctx q (p b) (t b) :=
  allMenus c.ctx q lim (earlyFinite ..) (lateFinite ..) p t tp tt

theorem togetherLe (ctx : Context) (q : ℕ) (lim : ctx.common+ctx.extra ≤ q)
    (hc : ∀ b ∈ ctx.blocks,0 ≤ b.u)
    {p P : ℕ → ℚ[X]} {t T : ℕ → ℕ → ℚ[X]}
    (a : ∀ r ≤ q,Dominates q (p r) (P r))
    (b : ∀ s ≤ ctx.extra, ∀ r ≤ q, Dominates q (t s r) (T s r)) :
    together ctx q p t ≤ together ctx q P T := by
  apply sum_le_sum
  intro s hs
  apply sum_le_sum
  intro r hr
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  simp only [mem_range] at hs hr hi hj
  have h := Nat.mul_le_mul_left (q+1) (show i ≤ q by omega)
  exact mul_le_mul_of_nonneg_right (productLe (a r (by omega)) (b s (by omega) r (by omega))
    (by omega)) (bounds _ _ _ _ _ _ _ _ _ hc).1

theorem billUpper (c : Cell) (q : ℕ) (d : Fin 4) (m v : Mask) (s : Selection)
    (lim : c.ctx.common+c.ctx.extra ≤ q)
    (hc : ∀ b ∈ c.ctx.blocks,0 ≤ b.u)
    (P : Region → ℕ → ℚ[X]) (T : Region → ℕ → ℕ → ℚ[X])
    (tp : ∀ b,∀ r ≤ q, PackedRow.Bounds q (PackedRow.earlyQuote q c.withheldCount c.debits d m s)
      (earlyPart c.ctx b q r) (P b r))
    (tt : ∀ b,∀ a ≤ c.ctx.extra,∀ r ≤ q, PackedRow.Bounds q (PackedRow.lateQuote q c.ctx.load c.limit v s)
      (latePart c.ctx b q a r) (T b a r)) :
    bill c q d m v s ≤
      ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,together c.ctx q (P b) (T b) := by
  choose p hp using fun b r =>
    tracks_exists (earlyFinite q c.withheldCount c.debits d m s) (earlyPart c.ctx b q r)
  choose t ht using fun b a r =>
    tracks_exists (lateFinite q c.ctx.load c.limit v s) (latePart c.ctx b q a r)
  rw [Temperature.billMenus c q d m v s lim p t hp ht]
  apply sum_le_sum
  intro b _
  refine togetherLe _ _ lim hc ?_ ?_
  · intro r hr i hi
    rw [hp b r i]
    exact tp b r hr i hi
  intro a ha r hr i hi
  rw [ht b a r i]
  exact tt b a ha r hr i hi
def menuCost (W : Library) (q : ℕ) (d : Fin 4) (count : ℕ) (m v : Mask) (c : Cell) :=
  ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
    together c.ctx q (W.P q d count m b) (W.T q d c.limit v b)

