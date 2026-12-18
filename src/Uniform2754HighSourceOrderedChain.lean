import Uniform2754BlockFoldGeneric
/-!
The helper chain over one 4-day block, generic in the helper status and in the block state (amine-s1).  DRAFT, UNTESTED (not built).  No `sorry`.

`OrderedHelper.lean` fixed the chain for the statuses b / c / x and the state "number of companions".  The ordered cells need more statuses (released
helpers of age 1..3 blocks with a tag, and a pooled status for untracked ones) and the Window of `Uniform2754LateBlockFold` as the state.  Both are
parameters here:

* `Σ` : the helper statuses; `Chain Σ` gives, per day, the choice weights, the next status and whether the choice resolves the day (given the helper's win bit);
* `S` : the block state; `start : S → Fin q → Σ` is the initial status of every helper, `finish : (Fin q → Σ) → S` the state read off the end statuses (for the
  Window: `live` = number of companions, `x, y, z` the shift register of diverged helpers with their tag counts, `other` the untracked ones, which carry the
  dominating rate row, so a coarsened state is still an upper bound).

The kernel entry is the probability of the model chain that the required days are resolved and the end state is `s'`; the kernel is monotone for
every parameter choice with nonnegative weights.  The instance for the ordered cells supplies the statuses and rows, `start`, `finish`, and a `Window`.
-/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
namespace OrderedChain
open Finset
noncomputable section
open scoped Classical

variable {Sg : Type}

abbrev Pat := Fin 4 → Bool
abbrev Path := Fin 4 → Fin 3

/-- The one-day law of a helper: weights, next status, resolution flag. -/
structure Chain (Sg : Type) where
  w : Fin 4 → Sg → Fin 3 → ℚ
  next : Fin 4 → Sg → Fin 3 → Sg
  res : Fin 4 → Bool → Sg → Fin 3 → Bool
  kap : Fin 4 → ℚ

def Chain.Good (C : Chain Sg) : Prop :=
  (∀ d s i, 0 ≤ C.w d s i) ∧ (∀ d, 0 ≤ C.kap d ∧ C.kap d ≤ 1)

def Chain.trace (C : Chain Sg) (s0 : Sg) (p : Path) : ℕ → Sg
  | 0 => s0
  | d+1 => if h : d < 4 then C.next ⟨d,h⟩ (Chain.trace C s0 p d) (p ⟨d,h⟩) else Chain.trace C s0 p d

def Chain.pathW (C : Chain Sg) (s0 : Sg) (p : Path) : ℚ :=
  ∏ d : Fin 4, C.w d (C.trace s0 p d.val) (p d)

def Chain.resAt (C : Chain Sg) (win : Pat) (s0 : Sg) (p : Path) (d : Fin 4) : Bool :=
  C.res d (win d) (C.trace s0 p d.val) (p d)

def Chain.endOf (C : Chain Sg) (s0 : Sg) (p : Path) : Sg := C.trace s0 p 4

def Chain.helperW (C : Chain Sg) (patW : Pat → ℚ) (s0 : Sg) (o : Pat × Path) : ℚ :=
  patW o.1 * C.pathW s0 o.2

variable [Fintype Sg] {S : Type}

/-- **Kernel entry**: probability that every day of `R` is resolved (by a cover or a helper) and the end state is `s'`, from state `s`. -/
def entry (C : Chain Sg) (q : ℕ) (start : S → Fin q → Sg) (finish : (Fin q → Sg) → S)
    (R : Finset (Fin 4)) (patW : Pat → ℚ) (s s' : S) : ℚ :=
  ∑ cov : Fin 4 → Bool, (∏ d, if cov d then C.kap d else 1 - C.kap d) *
    ∑ o : Fin q → Pat × Path,
      (∏ i, C.helperW patW (start s i) (o i)) *
      (if (∀ d ∈ R, cov d = true ∨ ∃ i, C.resAt (o i).1 (start s i) (o i).2 d = true) ∧
          finish (fun i => C.endOf (start s i) (o i).2) = s' then 1 else 0)

/-- The block kernel on value vectors over the states in `supp` (the finite support of the end states). -/
def kernel (C : Chain Sg) (q : ℕ) (start : S → Fin q → Sg) (finish : (Fin q → Sg) → S)
    (R : Finset (Fin 4)) (patW : Pat → ℚ) (supp : Finset S) :
    _root_.Uniform2754.BlockFold.Kernel S ℚ :=
  fun F s => ∑ s' ∈ supp, entry C q start finish R patW s s' * F s'

theorem entry_nonneg (C : Chain Sg) (hC : C.Good) (q : ℕ) (start : S → Fin q → Sg)
    (finish : (Fin q → Sg) → S) (R : Finset (Fin 4)) {patW : Pat → ℚ} (hp : ∀ x, 0 ≤ patW x)
    (s s' : S) : 0 ≤ entry C q start finish R patW s s' := by
  unfold entry
  refine sum_nonneg fun cov _ => mul_nonneg (prod_nonneg fun d _ => ?_) (sum_nonneg fun o _ => ?_)
  · obtain ⟨k0,k1⟩ := hC.2 d
    split_ifs
    · exact k0
    · linarith
  · refine mul_nonneg (prod_nonneg fun i _ => ?_) ?_
    · exact mul_nonneg (hp _) (prod_nonneg fun d _ => hC.1 _ _ _)
    · exact ite_nonneg zero_le_one le_rfl

theorem kernel_mono (C : Chain Sg) (hC : C.Good) (q : ℕ) (start : S → Fin q → Sg)
    (finish : (Fin q → Sg) → S) (R : Finset (Fin 4)) {patW : Pat → ℚ} (hp : ∀ x, 0 ≤ patW x)
    (supp : Finset S) :
    _root_.Uniform2754.BlockFold.Mono (kernel C q start finish R patW supp) := by
  intro F F' hF s
  exact sum_le_sum fun s' _ =>
    mul_le_mul_of_nonneg_left (hF s') (entry_nonneg C hC q start finish R hp s s')

#print axioms kernel_mono
end
end OrderedChain
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
