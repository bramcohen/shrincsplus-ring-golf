import Uniform2754ChainRimQuote
import Uniform2754ChainRimLift
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim.PackedRow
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


open Polynomial


theorem aggregateNN (cs : List Assignment.Block) (hc : ∀ b ∈ cs,0 ≤ b.u)
    (f : Eval) (h : ∀ i j,0 ≤ f i j) : 0 ≤ Assignment.aggregate cs f := by
  induction cs generalizing f with
  | nil => exact h ..
  | cons b cs ih =>
    rw [Assignment.aggregate,category]
    apply sum_nonneg
    intro i _
    exact mul_nonneg (by positivity)
      (mul_nonneg (pow_nonneg (hc b (by simp)) _)
        (ih (fun t ht => hc t (by simp [ht])) _ (fun _ _ => h ..)))

theorem kernelNN (ctx : Context) (hc : ∀ b ∈ ctx.blocks,0 ≤ b.u)
    (s d j : ℕ) :
    0 ≤ kernelCost s ctx.extra ctx.dark ctx.recent ctx.active ctx.blocks d j := by
  unfold kernelCost
  refine mul_nonneg (by positivity) (aggregateNN _ hc _ ?_)
  intro a k
  split
  · exact sleepingNN ..
  exact le_rfl

def Dominates (q : ℕ) (x y : ℚ[X]) :=
  ∀ i ≤ (q+1)*q+q, |x.coeff i| ≤ y.coeff i

theorem productLe {p t P T : ℚ[X]} {q : ℕ} (a : Dominates q p P) (b : Dominates q t T)
    {n : ℕ} (h : n ≤ (q+1)*q+q) :
    (p*t).coeff n ≤ (P*T).coeff n := by
  rw [coeff_mul,coeff_mul]
  apply sum_le_sum
  intro i hi
  have m := HasAntidiagonal.mem_antidiagonal.mp hi
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_mul (a i.1 (by omega)) (b i.2 (by omega)) (abs_nonneg _)
    ((abs_nonneg _).trans (a i.1 (by omega)))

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
    (by omega)) (kernelNN ctx hc _ _ _)

def Bounds {U : Type} (q : ℕ) (f : Quote U) (F : U → ℚ[X]) (p : ℚ[X]) :=
  ∀ i ≤ (q+1)*q+q, |f (fun x => (F x).coeff i)| ≤ p.coeff i

theorem billUpper (c : Cell) (q : ℕ) (d : Fin 4) (m v : Mask) (s : Selection)
    (lim : c.ctx.common+c.ctx.extra ≤ q)
    (hc : ∀ b ∈ c.ctx.blocks,0 ≤ b.u)
    (P : Region → ℕ → ℚ[X]) (T : Region → ℕ → ℕ → ℚ[X])
    (tp : ∀ b,∀ r ≤ q, Bounds q (earlyQuote q c.withheldCount c.debits d m s)
      (earlyPart c.ctx b q r) (P b r))
    (tt : ∀ b,∀ a ≤ c.ctx.extra,∀ r ≤ q, Bounds q (lateQuote q c.ctx.load c.limit v s)
      (latePart c.ctx b q a r) (T b a r)) :
    c.bill q d m v s ≤
      ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,together c.ctx q (P b) (T b) := by
  choose p hp using fun b r =>
    tracks_exists (earlyFinite q c.withheldCount c.debits d m s) (earlyPart c.ctx b q r)
  choose t ht using fun b a r =>
    tracks_exists (lateFinite q c.ctx.load c.limit v s) (latePart c.ctx b q a r)
  rw [billMenus c q d m v s lim p t hp ht]
  apply sum_le_sum
  intro b _
  refine togetherLe _ _ lim hc ?_ ?_
  · intro r hr i hi
    rw [hp b r i]
    exact tp b r hr i hi
  intro a ha r hr i hi
  rw [ht b a r i]
  exact tt b a ha r hr i hi
-- Prices depend on the first active count or last limit, never the whole history.
structure Library where
  P : ℕ → Fin 4 → ℕ → Mask → Region → ℕ → ℚ[X]
  T : ℕ → Fin 4 → ℕ → Mask → Region → ℕ → ℕ → ℚ[X]

def earlyInput (q : ℕ) (d : Fin 4) (count : ℕ) (m : Mask) :=
  earlyQuote q (count*(2^(d.val+1)-2))
    (fun i => Wide.demand q (Ordinary2754.cap q) 28 i 8 - q * (2^(i.val+1)-2))
    d m (program q d)

def shell (q : ℕ) : Context := ⟨q,0,0,0,0,0,2,[]⟩

structure Library.Ready (W : Library) : Prop where
  front : ∀ q,3 ≤ q → q ≤ 28 → ∀ d,∀ count ≤ q,∀ m ∈ Bands.first d,∀ b,∀ r ≤ q,
    Bounds q (earlyInput q d count m) (earlyPart (shell q) b q r) (W.P q d count m b r)
  rear : ∀ q,3 ≤ q → q ≤ 28 → ∀ d,∀ limit ≤ q,∀ v b,∀ a ≤ q,∀ r ≤ q,
    Bounds q (lateQuote q q limit v (program q d))
      (latePart (shell q) b q a r) (W.T q d limit v b a r)

def Library.cost (W : Library) (q : ℕ) (d : Fin 4) (count : ℕ) (m v : Mask) (c : Cell) :=
  ∑ b ∈ ([.short,.early,.late] : List Region).toFinset,
    together c.ctx q (W.P q d count m b) (W.T q d c.limit v b)

def Library.word (W : Library) (q : ℕ) (d : Fin 4) : WordPrice :=
  fun seven m k a t h tag v c n u r =>
    W.cost q d (seven.base.lit+a) m v (terminal q d seven (seven.step k a t h tag) a n c u r)


theorem Library.cell (W : Library) (ready : W.Ready) {n : ℕ} (lo : 3 ≤ n) (hi : n ≤ 28)
    (d : Fin 4) {m : Mask} (hm : m ∈ Bands.first d) (v : Mask) (s t : Marked)
    (p y c u r : ℕ) (total : s.base.lit+p ≤ n) (last : t.base.lit+y ≤ n) :
    let x := terminal n d s t p y c u r
    x.bill n d m v (program n d) ≤ W.cost n d (s.base.lit+p) m v x := by
  intro x
  have lim : x.ctx.common+x.ctx.extra ≤ n := by
    change n-(s.base.lit+p+y)+(s.base.lit+p-t.base.lit) ≤ n
    omega
  have cap : x.limit ≤ n := by
    change (if t.base.lit+y ≤ 5 then t.base.lit+y else min n (blockLimit (t.base.lit+y))) ≤ n
    split <;> omega
  have hc : ∀ b ∈ x.ctx.blocks,0 ≤ b.u := by
    intro b hb
    simp only [x,terminal,five,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl|rfl|rfl <;> norm_num
  refine billUpper x n d m v (program n d) lim hc (W.P n d (s.base.lit+p) m)
    (W.T n d x.limit v) ?_ ?_
  · exact ready.front n lo hi d (s.base.lit+p) total m hm
  intro b a ha j hj
  have same : latePart x.ctx b n a j = latePart (shell n) b n a j := by
    funext V
    cases V <;> rfl
  rw [same]
  exact ready.rear n lo hi d x.limit cap v b a (by omega) j hj

set_option maxHeartbeats 700000 in
theorem Library.valid [Fact _root_.Uniform2754.WarmReplay] (W : Library) (ready : W.Ready) :
    Bands.Cohorts.ChainRim.Direct guide (fun _ _ q d => W.word q d) := by
  intro j hj i n lo hi d a g well m hm r hr tr act z hz endA pay tagOk
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  obtain ⟨P,hP⟩ := toTerminal (d:=d) well hr hz pay
  rw [Fintype.card_fin] at hP
  refine tariffsFromRun P hu well.ready (by simpa using hi) (w:=2)
    (fun _ hx => directSlot well hr hz hx hu) ?_
  change Check n d m (program n d) (fun v =>
     Bands.Cohorts.profile z (Cohorts.moved 7 g r)
       (Bands.Cohorts.lookup g r m (W.word n d) v)) (physical P n 2)
  rw [hP]
  have total : (detail 7 g).base.lit + Bands.activations g r ≤ n := by
    change (Cohorts.live g).card + Bands.activations g r ≤ n
    rw [←onCard hr]
    simpa using card_le_univ (univ.filter fun j => r j ≠ .dark)
  let eight := detail 8 (Cohorts.moved 7 g r)
  have last : eight.base.lit + Bands.activations (Cohorts.moved 7 g r) z ≤ n := by
    change (Cohorts.live (Cohorts.moved 7 g r)).card + Bands.activations (Cohorts.moved 7 g r) z ≤ n
    have z8 := onCard hz
    rw [show (Cohorts.live (Cohorts.moved 7 g r)).card + Bands.activations (Cohorts.moved 7 g r) z = _ from z8.symm]
    simpa using card_le_univ (univ.filter fun j => z j ≠ .dark)
  intro v
  have bound := W.cell ready lo hi d hm v (detail 7 g) eight (Bands.activations g r)
    (Bands.activations (Cohorts.moved 7 g r) z)
    (Cohorts.live (Cohorts.moved 8 (Cohorts.moved 7 g r) z)).card
    (Cohorts.late 8 (Cohorts.moved 7 g r) z) (Cohorts.hits 8 (Cohorts.moved 7 g r) z)
    total last
  unfold eight at bound
  rw [nextMarks well hr 7 rfl m tr.ne'] at bound
  rw [nextMarks well hr 7 rfl m tr.ne']
  exact bound.trans (le_max_right ..)

theorem tailInvoice (q z : ℕ) (d : Fin 4) (h : 2 ≤ d.val) (n : ℕ) (hn : 10 < n) :
    Wide.invoice q z 32 d n = Wide.invoice q z 32 d 11 := by
  have a : ¬n ≤ 5 := by omega
  have b : ¬n ≤ 10 := by omega
  rcases (show d=2 ∨ d=3 by omega) with rfl|rfl <;> norm_num [Wide.invoice,Wide.depth,a,b]

theorem floorLimit (q z : ℕ) (d : Fin 4) (h : 2 ≤ d.val) (n : ℕ) (hn : 10<n) :
    floorDue q z d n = floorDue q z d 11 := by
  apply le_antisymm
  · refine Finset.le_inf' _ _ ?_
    intro i _
    exact Finset.inf'_le _ (mem_univ (⟨i.val,by omega⟩ : Fin (n+1)))
  refine Finset.le_inf' _ _ ?_
  intro i _
  by_cases a : i.val ≤ 11
  · exact Finset.inf'_le _ (mem_univ (⟨i.val,by omega⟩ : Fin (11+1)))
  change _ ≤ Wide.invoice q z 32 d i.val
  rw [tailInvoice q z d h _ (by omega)]
  exact Finset.inf'_le _ (mem_univ (⟨11,by decide⟩ : Fin (11+1)))

theorem reduceLimit (q total n : ℕ) (v : Mask) (s : Selection) (hn : 10<n) :
    lateQuote q total n v s = lateQuote q total 11 v s := by
  funext f
  unfold lateQuote
  refine congrArg (fun G : Quote Cards => G (fun l => f l.reverse)) ?_
  unfold fine
  dsimp only
  split
  · split
    · rename_i h
      rw [floorLimit _ _ _ h.1 _ hn]
    rfl
  rfl

