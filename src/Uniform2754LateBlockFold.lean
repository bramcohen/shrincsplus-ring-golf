import Uniform2754BlockFoldGeneric
/-!
The Late block fold, as one library to instantiate (danieljperry-c1, CH38).

The Late rows (`Uniform2754ChainLateProofSwitch.lean`, 936 rows at dates 32..43) are a fold over
the eight-date docket, in the shape `BLOCK_STATE.md` fixes and `JointReplay` computes.  This file
states that fold once, over `Uniform2754.BlockFold`, with every piece that differs between the Late
rows, the Three roles and the Warm loads left as a parameter.  Nothing here is specific to a load,
a width or a date, and nothing here is data.

* `Window` is the block state: the in-flag `i`, the live companions `k`, the three diverged age
  buckets `x, y, z`, the packed tag bits and the pooled `other` field.  Only the value vector
  `Vec Window ℕ` passes between blocks, which is why the inter-block communication is small.
* `Rate` and `Bank` are the thinning kernel: `bank m k e l i` lists the outcomes
  `(out-flag, tag bit, survivors, weight)` of `e` early and `l` late arrivals on `k` live
  companions.  This is the registry `rates[m][k][e][l][i]`; it is a **parameter** here, so an
  instantiation may supply it as data or as a Lean generator.
* `arrive` is the arrival weight `W[e][l]` and `factors` the per-`(k, a)` scale; both are closed
  forms in the instantiation (products of per-helper arrival factors), and both are parameters.
* `succ` is the shift register that moves `(k, x, y, z, tags)` to the next block.
* `lateKernel` assembles them exactly as one `JointReplay` block does: sum over `a = e + l` up to
  the state's cut, arrival weight times thinning weight times the next page at the successor, then
  ceiling division by the block denominator and the pad.

`lateKernel_mono` is the one proof the generic library needs (`Mono`), and it holds for every
parameter choice because the arithmetic is over `ℕ`.  `MenuStep` is the decidable per-state check
an instantiation discharges by `decide +kernel`, `step_of_menu` turns it into a `Step`, and
`lateRowBound` closes the chain: a valid page list dominates the exact fold under the entry
mixture, which is the `firstPrice` analogue (`C(n,k) (u-1)^(n-k)` on the root states).

No `sorry`.  No data, no imports beyond the generic library.
-/
namespace Uniform2754.LateBlockFold

open Finset BlockFold

/-- The block state of `BLOCK_STATE.md`, as `JointReplay` keys it. -/
structure Window where
  flag : Bool
  live : ℕ
  x : ℕ
  y : ℕ
  z : ℕ
  tag : ℕ
  other : ℕ
deriving DecidableEq, Repr

/-- One outcome of the thinning kernel. -/
structure Rate where
  out : Bool
  tag : ℕ
  surv : ℕ
  wt : ℕ
deriving DecidableEq, Repr

/-- The thinning kernel `rates[m][k][e][l][i]`, a parameter: data or a generator. -/
abbrev Bank := ℕ → ℕ → ℕ → ℕ → Bool → List Rate

/-- Ceiling division, the rounding `JointReplay` uses on each page entry. -/
def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

theorem cdiv_mono {a a' : ℕ} (b : ℕ) (h : a ≤ a') : cdiv a b ≤ cdiv a' b :=
  Nat.div_le_div_right (by omega)

/-- The parameters of a block: its kernel index, denominator, pad, cut, arrival weights, scale and
successor.  `arrive w e l` is `W[e][l]` at `w`, `factors w a` the per-`(k, a)` scale. -/
structure Block where
  idx : ℕ
  den : ℕ
  pad : ℕ
  cut : Window → ℕ
  arrive : Window → ℕ → ℕ → ℕ
  factors : Window → ℕ → ℕ
  succ : Window → ℕ → ℕ → Rate → Window

variable (bank : Bank)

/-- The thinning sum at one arrival split: `∑ (o, t, s, v), v · F (succ …)`. -/
def thin (B : Block) (F : Vec Window ℕ) (w : Window) (e l : ℕ) : ℕ :=
  ((bank B.idx w.live e l w.flag).map fun r => r.wt * F (B.succ w e l r)).sum

theorem thin_mono (B : Block) {F F' : Vec Window ℕ} (h : Vle F F') (w : Window) (e l : ℕ) :
    thin bank B F w e l ≤ thin bank B F' w e l := by
  unfold thin
  exact List.sum_le_sum fun r _ => Nat.mul_le_mul_left _ (h _)

/-- One block of the fold, exactly as `JointReplay` computes a page entry. -/
def lateKernel (B : Block) : Kernel Window ℕ := fun F w =>
  cdiv (∑ a ∈ range (B.cut w + 1), ∑ e ∈ range (a + 1),
    B.arrive w e (a - e) * B.factors w a * thin bank B F w e (a - e)) B.den + B.pad

theorem lateKernel_mono (B : Block) : Mono (lateKernel bank B) := by
  intro F F' h w
  unfold lateKernel
  refine Nat.add_le_add_right (cdiv_mono _ ?_) _
  refine sum_le_sum fun a _ => sum_le_sum fun e _ => ?_
  exact Nat.mul_le_mul_left _ (thin_mono bank B h w e (a - e))

/-! ### The per-state check an instantiation discharges

`Step` quantifies over every window; a stored page is a lookup on a finite menu.  `MenuStep` is the
decidable part, and `step_of_menu` adds the off-menu obligation, which an instantiation meets by
construction of its default entry (`JointReplay`'s pooled key). -/

def MenuStep (K : ℕ → Kernel Window ℕ) (b : ℕ) (F G : Vec Window ℕ) (menu : Finset Window) : Prop :=
  ∀ w ∈ menu, K b F w ≤ G w

instance (K : ℕ → Kernel Window ℕ) (b : ℕ) (F G : Vec Window ℕ) (menu : Finset Window) :
    Decidable (MenuStep K b F G menu) := by
  unfold MenuStep; infer_instance

theorem step_of_menu (K : ℕ → Kernel Window ℕ) (b : ℕ) (F G : Vec Window ℕ) (menu : Finset Window)
    (on : MenuStep K b F G menu) (off : ∀ w ∉ menu, K b F w ≤ G w) : Step K b F G := by
  intro w
  by_cases h : w ∈ menu
  · exact on w h
  · exact off w h

/-! ### Entry: the `firstPrice` mixture

The root states are `(false, k, 0, 0, 0, 0, 0)` for `k ≤ n` companions, weighted
`C(n, k) · (u-1)^(n-k)`, which is the binomial entry distribution of `BLOCK_STATE.md`. -/

def root (k : ℕ) : Window := ⟨false, k, 0, 0, 0, 0, 0⟩

def rootWeight (n u k : ℕ) : ℕ := n.choose k * (u - 1) ^ (n - k)

def lateEntry (n u : ℕ) (V : Vec Window ℕ) : ℕ :=
  EntryMixVia (range (n + 1)) root (rootWeight n u) V

theorem lateEntry_mono (n u : ℕ) {V V' : Vec Window ℕ} (h : Vle V V') :
    lateEntry n u V ≤ lateEntry n u V' :=
  entryMixVia_mono _ _ _ (fun _ _ => Nat.zero_le _) h

/-- **The row bound.**  A page list that is valid block by block from the terminal page dominates
the exact fold under the entry mixture.  `bs` is the docket, first block first; `Seed` is the
terminal page (dates 32..39, the `ProjectedCensus` side) and `Top` the stored root page. -/
theorem lateRowBound (B : ℕ → Block) (n u : ℕ) (bs : List ℕ) {Seed Top : Vec Window ℕ}
    (r : Reach (fun b => lateKernel bank (B b)) bs Seed Top) :
    lateEntry n u (foldVal (fun b => lateKernel bank (B b)) bs Seed) ≤ lateEntry n u Top :=
  lateEntry_mono n u
    (reach_dominates _ (fun b => lateKernel_mono bank (B b)) bs r)

#print axioms lateKernel_mono
#print axioms step_of_menu
#print axioms lateRowBound

end Uniform2754.LateBlockFold
