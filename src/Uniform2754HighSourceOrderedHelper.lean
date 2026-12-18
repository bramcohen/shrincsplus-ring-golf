import Uniform2754BlockFoldGeneric
/-!
The model's helper law over one 4-day block, as a finite product, and the census kernel it defines (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.

This is step (1) of the plan ruled by primary: the kernel IS the probability of the model's helper chain, so its entries are nonnegative by construction
(`Mono`), and the signed inclusion-exclusion of model.py is only an identity for it (step 3), never applied with inflated rates.

The chain (model.py `helper_poly`, R days only): a helper is a companion `c` (on the target's site), background `b` (pending) or diverged `x`
(absorbing inside the block).  One day, with the helper's win bit `win` (its codebook digit reaches the target's):
  * `c`: diverge (prob 1/2, resolves the day, becomes `x`) or follow (prob 1/2, resolves iff `win`, stays `c`);
  * `b`: alias resolve (`alpha`, resolves, stays `b`), arrive (`beta`, becomes `c`, no resolution), nothing (`1 - alpha - beta`);
  * `x`: nothing.
The day is also resolved by a cover with probability `kap` (independent).  The block event is: every required day is resolved.  The kernel entry
`entry q R rates patW c c'` is the probability that the event holds and exactly `c'` helpers end as companions, starting from `c` companions among `q`
helpers; `patW` is the law of one helper's win pattern given the target's word.  `blockKernelW` sums over the target's words with their weights.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedBlock
open Finset
noncomputable section

/-- Status of a helper inside a block. -/
inductive HS | b | c | x
deriving DecidableEq

instance : Fintype HS := ⟨{HS.b, HS.c, HS.x}, by intro s; cases s <;> simp⟩

/-- Per-day rates: alias resolve of a background helper, arrival of a background helper, depth-2 cover. -/
structure DayRates where
  alpha : ℚ
  beta : ℚ
  kap : ℚ

def DayRates.Good (r : DayRates) : Prop :=
  0 ≤ r.alpha ∧ 0 ≤ r.beta ∧ r.alpha + r.beta ≤ 1 ∧ 0 ≤ r.kap ∧ r.kap ≤ 1

/-- Probability of choice `i` of a helper with status `s` on a day. -/
def stepW (r : DayRates) : HS → Fin 3 → ℚ
  | .c, i => if i = 2 then 0 else 1/2
  | .b, i => if i = 0 then r.alpha else if i = 1 then r.beta else 1 - r.alpha - r.beta
  | .x, i => if i = 0 then 1 else 0

def stepNext : HS → Fin 3 → HS
  | .c, i => if i = 0 then .x else .c
  | .b, i => if i = 1 then .c else .b
  | .x, _ => .x

/-- Does the choice resolve the day (given the helper's win bit)? -/
def stepRes (win : Bool) : HS → Fin 3 → Bool
  | .c, i => if i = 0 then true else if i = 1 then win else false
  | .b, i => decide (i = 0)
  | .x, _ => false

abbrev Pat := Fin 4 → Bool
abbrev Path := Fin 4 → Fin 3

/-- Status of a helper before day `d` of its path. -/
def trace (s0 : HS) (p : Path) : ℕ → HS
  | 0 => s0
  | d+1 => if h : d < 4 then stepNext (trace s0 p d) (p ⟨d,h⟩) else trace s0 p d

def pathW (rates : Fin 4 → DayRates) (s0 : HS) (p : Path) : ℚ :=
  ∏ d : Fin 4, stepW (rates d) (trace s0 p d.val) (p d)

def resAt (win : Pat) (s0 : HS) (p : Path) (d : Fin 4) : Bool :=
  stepRes (win d) (trace s0 p d.val) (p d)

def endState (s0 : HS) (p : Path) : HS := trace s0 p 4

/-- Helper `i` of a bucket with `c` companions starts as a companion iff `i < c`. -/
def startOf {q : ℕ} (c : ℕ) (i : Fin q) : HS := if i.val < c then .c else .b

/-- Weight of one helper's outcome: its win pattern and its path. -/
def helperW (rates : Fin 4 → DayRates) (patW : Pat → ℚ) (s0 : HS) (o : Pat × Path) : ℚ :=
  patW o.1 * pathW rates s0 o.2

/-- **The census kernel entry** of one block: probability that every day of `R` is resolved (by a cover or by a helper) and exactly `c'` helpers end
as companions, from `c` companions among `q` helpers. -/
def entry (q : ℕ) (R : Finset (Fin 4)) (rates : Fin 4 → DayRates) (patW : Pat → ℚ) (c c' : ℕ) : ℚ :=
  ∑ cov : Fin 4 → Bool, (∏ d, if cov d then (rates d).kap else 1 - (rates d).kap) *
    ∑ o : Fin q → Pat × Path,
      (∏ i, helperW rates patW (startOf c i) (o i)) *
      (if (∀ d ∈ R, cov d = true ∨ ∃ i, resAt (o i).1 (startOf c i) (o i).2 d = true) ∧
          (univ.filter fun i => endState (startOf c i) (o i).2 = .c).card = c' then 1 else 0)

/-- The block kernel on value vectors indexed by the companion count, for one target word. -/
def blockKernel (q : ℕ) (R : Finset (Fin 4)) (rates : Fin 4 → DayRates) (patW : Pat → ℚ) :
    _root_.Uniform2754.BlockFold.Kernel ℕ ℚ :=
  fun F c => ∑ c' ∈ range (q+1), entry q R rates patW c c' * F c'

/-- Sum over the target's words `W : Fin m` with weights `wt` and win-pattern laws `patW W`. -/
def blockKernelW {m : ℕ} (q : ℕ) (R : Finset (Fin 4)) (rates : Fin 4 → DayRates) (wt : Fin m → ℚ)
    (patW : Fin m → Pat → ℚ) : _root_.Uniform2754.BlockFold.Kernel ℕ ℚ :=
  fun F c => ∑ W, wt W * blockKernel q R rates (patW W) F c

theorem stepW_nonneg {r : DayRates} (h : r.Good) (s : HS) (i : Fin 3) : 0 ≤ stepW r s i := by
  obtain ⟨a,b,ab,_,_⟩ := h
  cases s <;> simp only [stepW] <;> split_ifs <;> linarith

theorem pathW_nonneg {rates : Fin 4 → DayRates} (h : ∀ d, (rates d).Good) (s0 : HS) (p : Path) :
    0 ≤ pathW rates s0 p :=
  prod_nonneg fun d _ => stepW_nonneg (h d) _ _

theorem helperW_nonneg {rates : Fin 4 → DayRates} (h : ∀ d, (rates d).Good) {patW : Pat → ℚ}
    (hp : ∀ x, 0 ≤ patW x) (s0 : HS) (o : Pat × Path) : 0 ≤ helperW rates patW s0 o :=
  mul_nonneg (hp _) (pathW_nonneg h _ _)

theorem entry_nonneg {q : ℕ} (R : Finset (Fin 4)) {rates : Fin 4 → DayRates} (h : ∀ d, (rates d).Good)
    {patW : Pat → ℚ} (hp : ∀ x, 0 ≤ patW x) (c c' : ℕ) : 0 ≤ entry q R rates patW c c' := by
  unfold entry
  refine sum_nonneg fun cov _ => mul_nonneg (prod_nonneg fun d _ => ?_) (sum_nonneg fun o _ => ?_)
  · obtain ⟨_,_,_,k0,k1⟩ := h d
    split_ifs
    · exact k0
    · linarith
  · refine mul_nonneg (prod_nonneg fun i _ => helperW_nonneg h hp _ _) ?_
    split_ifs <;> norm_num

/-- The census kernel is monotone: its entries are probabilities of the model's helper chain. -/
theorem blockKernel_mono (q : ℕ) (R : Finset (Fin 4)) {rates : Fin 4 → DayRates}
    (h : ∀ d, (rates d).Good) {patW : Pat → ℚ} (hp : ∀ x, 0 ≤ patW x) :
    _root_.Uniform2754.BlockFold.Mono (blockKernel q R rates patW) := by
  intro F F' hF c
  exact sum_le_sum fun c' _ => mul_le_mul_of_nonneg_left (hF c') (entry_nonneg R h hp c c')

theorem blockKernelW_mono {m : ℕ} (q : ℕ) (R : Finset (Fin 4)) {rates : Fin 4 → DayRates}
    (h : ∀ d, (rates d).Good) {wt : Fin m → ℚ} (hw : ∀ W, 0 ≤ wt W) {patW : Fin m → Pat → ℚ}
    (hp : ∀ W x, 0 ≤ patW W x) :
    _root_.Uniform2754.BlockFold.Mono (blockKernelW q R rates wt patW) := by
  intro F F' hF c
  exact sum_le_sum fun W _ =>
    mul_le_mul_of_nonneg_left (blockKernel_mono q R h (hp W) F F' hF c) (hw W)

#print axioms blockKernel_mono
#print axioms blockKernelW_mono
end
end OrderedBlock
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
