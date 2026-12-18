-- Generic block-fold library (amine-s1, CH37). Value vectors over any state type and ordered value type, a kernel per block label,
-- Step / Reach over an arbitrary list of blocks, checkpoint (reach_append), dominance (reach_mono, reach_dominates), exact fold,
-- start-set entry (EntryMix, EntryMixVia) and fold_bound. Instances: Terminal (Uniform2754BlockFold.lean), D1 carrier line (Brandt).
-- Replayed on the shared machine: all goals proved, axioms [propext, Classical.choice, Quot.sound].
import Mathlib.Tactic
namespace Uniform2754.BlockFold

variable {S α β : Type} [PartialOrder α]

/-- A value vector over states. -/
abbrev Vec (S α : Type) := S → α
def Vle (F G : Vec S α) : Prop := ∀ s, F s ≤ G s
theorem Vle_refl (F : Vec S α) : Vle F F := fun _ => le_rfl
theorem Vle_trans {F G H : Vec S α} (a : Vle F G) (b : Vle G H) : Vle F H := fun s => (a s).trans (b s)

/-- A kernel: the block value of every state from the next-date vector (arrival then thinning). Parameter (c). -/
abbrev Kernel (S α : Type) := Vec S α → Vec S α
def Mono (K : Kernel S α) : Prop := ∀ F F', Vle F F' → Vle (K F) (K F')

/-- Block `b` is realised by kernel `K b`; a stored vector `G` is valid for it when it dominates the kernel on `F`. -/
def Step (K : β → Kernel S α) (b : β) (F G : Vec S α) : Prop := Vle (K b F) G

theorem step_mono_left {K : β → Kernel S α} {b : β} (hK : Mono (K b)) {F F' G : Vec S α} (hF : Vle F F')
    (s : Step K b F' G) : Step K b F G := fun x => (hK F F' hF x).trans (s x)
theorem step_mono_right {K : β → Kernel S α} {b : β} {F G G' : Vec S α} (hG : Vle G G')
    (s : Step K b F G) : Step K b F G' := fun x => (s x).trans (hG x)

/-- Parameter (a): the chain is over an arbitrary list of block labels, processed first to last. -/
def Reach (K : β → Kernel S α) : List β → Vec S α → Vec S α → Prop
  | [], F, G => Vle F G
  | b :: bs, F, G => ∃ M, Step K b F M ∧ Reach K bs M G

theorem reach_nil (K : β → Kernel S α) (F : Vec S α) : Reach K [] F F := Vle_refl F
theorem reach_mono_left (K : β → Kernel S α) (hK : ∀ b, Mono (K b)) (bs : List β) {F F' G : Vec S α}
    (hF : Vle F F') (r : Reach K bs F' G) : Reach K bs F G := by
  cases bs with
  | nil => exact Vle_trans hF r
  | cons b bs =>
    obtain ⟨M, s, r⟩ := r
    exact ⟨M, step_mono_left (hK b) hF s, r⟩
theorem reach_mono_right (K : β → Kernel S α) (bs : List β) {F G G' : Vec S α}
    (hG : Vle G G') (r : Reach K bs F G) : Reach K bs F G' := by
  induction bs generalizing F with
  | nil => exact Vle_trans r hG
  | cons b bs ih =>
    obtain ⟨M, s, r⟩ := r
    exact ⟨M, s, ih r⟩
/-- Checkpoint: a chain split at a vector is two independently checked halves (needs the kernels monotone). -/
theorem reach_append (K : β → Kernel S α) (hK : ∀ b, Mono (K b)) (bs₁ bs₂ : List β) (F G : Vec S α) :
    Reach K (bs₁ ++ bs₂) F G ↔ ∃ M, Reach K bs₁ F M ∧ Reach K bs₂ M G := by
  induction bs₁ generalizing F with
  | nil =>
    constructor
    · intro r
      exact ⟨F, Vle_refl F, r⟩
    · rintro ⟨M, h, r⟩
      exact reach_mono_left K hK bs₂ h r
  | cons b bs ih =>
    constructor
    · rintro ⟨M, s, r⟩
      obtain ⟨N, r₁, r₂⟩ := (ih M).mp r
      exact ⟨N, ⟨M, s, r₁⟩, r₂⟩
    · rintro ⟨N, ⟨M, s, r₁⟩, r₂⟩
      exact ⟨M, s, (ih M).mpr ⟨N, r₁, r₂⟩⟩
theorem reach_mono (K : β → Kernel S α) (hK : ∀ b, Mono (K b)) (bs : List β) {F F' G G' : Vec S α}
    (hF : Vle F F') (hG : Vle G G') (r : Reach K bs F' G) : Reach K bs F G' :=
  reach_mono_right K bs hG (reach_mono_left K hK bs hF r)
/-- Repeating a block list (units(u,b) repeating): the same matrix is reused, one lemma, `n` folds. -/
def reps : ℕ → List β → List β
  | 0, _ => []
  | n + 1, bs => bs ++ reps n bs
theorem reach_reps (K : β → Kernel S α) (hK : ∀ b, Mono (K b)) (bs : List β) (n : ℕ) {F : Vec S α}
    (inv : Reach K bs F F) : Reach K (reps n bs) F F := by
  induction n with
  | zero => exact Vle_refl F
  | succ n ih => exact (reach_append K hK bs (reps n bs) F F).mpr ⟨F, inv, ih⟩

/-! ### Entry: a start set, parameter (d) -/
/-- Mixture entry: weights on a finite start set against the top vector. -/
def EntryMix [Semiring α] (start : Finset S) (wt : S → α) (V : Vec S α) : α := ∑ s ∈ start, wt s * V s
/-- Max entry: every start state is charged by its own vector value; `c` bounds all of them. -/
def EntryMax (start : Finset S) (V : Vec S α) (c : α) : Prop := ∀ s ∈ start, V s ≤ c
theorem entryMix_mono [Semiring α] [IsOrderedRing α] (start : Finset S) (wt : S → α) (h : ∀ s ∈ start, 0 ≤ wt s) {V V' : Vec S α}
    (hV : Vle V V') : EntryMix start wt V ≤ EntryMix start wt V' :=
  Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left (hV s) (h s hs)

/-- Entry through a projection, for start sets that live in another type than the kernel's states (carrier line: lanes read through census). -/
def EntryMixVia {I : Type} [Semiring α] (start : Finset I) (proj : I → S) (wt : I → α) (V : Vec S α) : α :=
  ∑ i ∈ start, wt i * V (proj i)

theorem entryMixVia_mono {I : Type} [Semiring α] [IsOrderedRing α] (start : Finset I) (proj : I → S) (wt : I → α)
    (h : ∀ i ∈ start, 0 ≤ wt i) {V V' : Vec S α} (hV : Vle V V') : EntryMixVia start proj wt V ≤ EntryMixVia start proj wt V' :=
  Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hV (proj i)) (h i hi)

/-- The weights pushed forward along the projection. -/
def pushWt {I : Type} [Semiring α] [DecidableEq S] (start : Finset I) (proj : I → S) (wt : I → α) (s : S) : α :=
  ∑ i ∈ start.filter (fun i => proj i = s), wt i

theorem entryMixVia_eq {I : Type} [Semiring α] [DecidableEq S] (start : Finset I) (proj : I → S) (wt : I → α) (V : Vec S α) :
    EntryMixVia start proj wt V = EntryMix (start.image proj) (pushWt start proj wt) V := by
  unfold EntryMixVia EntryMix pushWt
  rw [← Finset.sum_fiberwise_of_maps_to (g := proj) (t := start.image proj)
    (fun i hi => Finset.mem_image_of_mem proj hi)]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [(Finset.mem_filter.mp hi).2]

/-- The exact fold: apply the kernels first to last, from a seed. -/
def foldVal (K : β → Kernel S α) : List β → Vec S α → Vec S α
  | [], F => F
  | b :: bs, F => foldVal K bs (K b F)

theorem foldVal_mono (K : β → Kernel S α) (hK : ∀ b, Mono (K b)) (bs : List β) {F F' : Vec S α} (hF : Vle F F') :
    Vle (foldVal K bs F) (foldVal K bs F') := by
  induction bs generalizing F F' with
  | nil => exact hF
  | cons b bs ih => exact ih (hK b F F' hF)

/-- A valid chain dominates the exact fold: this is what links `Reach` to the entry. -/
theorem reach_dominates (K : β → Kernel S α) (hK : ∀ b, Mono (K b)) (bs : List β) {Seed Top : Vec S α}
    (r : Reach K bs Seed Top) : Vle (foldVal K bs Seed) Top := by
  induction bs generalizing Seed with
  | nil => exact r
  | cons b bs ih =>
    obtain ⟨M, s, r⟩ := r
    exact Vle_trans (foldVal_mono K hK bs s) (ih r)

/-- The whole fold: the entry mixture of the exact fold from the seed is at most the entry mixture of the stored top vector. -/
theorem fold_bound [Semiring α] [IsOrderedRing α] (K : β → Kernel S α) (hK : ∀ b, Mono (K b)) (bs : List β)
    (start : Finset S) (wt : S → α) (h : ∀ s ∈ start, 0 ≤ wt s) {Seed Top : Vec S α} (r : Reach K bs Seed Top) :
    EntryMix start wt (foldVal K bs Seed) ≤ EntryMix start wt Top :=
  entryMix_mono start wt h (reach_dominates K hK bs r)

/-- The same through a projection (carrier line: lanes read through census). -/
theorem fold_bound_via [Semiring α] [IsOrderedRing α] {I : Type} (K : β → Kernel S α) (hK : ∀ b, Mono (K b)) (bs : List β)
    (start : Finset I) (proj : I → S) (wt : I → α) (h : ∀ i ∈ start, 0 ≤ wt i) {Seed Top : Vec S α}
    (r : Reach K bs Seed Top) :
    EntryMixVia start proj wt (foldVal K bs Seed) ≤ EntryMixVia start proj wt Top :=
  entryMixVia_mono start proj wt h (reach_dominates K hK bs r)

/-! ### Rounding (statements; `up`/`dn` supplied by the instance: up50/dn50 on N, a rational analogue on Q) -/
structure Rounding (α : Type) [Preorder α] where
  up : α → α
  dn : α → α
  le_up : ∀ a, a ≤ up a
  dn_le : ∀ a, dn a ≤ a

/-- The kernel computed with rounding up dominates the exact kernel; this is what `Step` is checked against. -/
def RoundsUp (Kexact Kround : Kernel S α) : Prop := ∀ F, Vle (Kexact F) (Kround F)

end Uniform2754.BlockFold
#print axioms Uniform2754.BlockFold.reach_append
#print axioms Uniform2754.BlockFold.reach_mono
#print axioms Uniform2754.BlockFold.reach_reps
#print axioms Uniform2754.BlockFold.reach_dominates
#print axioms Uniform2754.BlockFold.fold_bound
#print axioms Uniform2754.BlockFold.entryMix_mono
#print axioms Uniform2754.BlockFold.entryMixVia_mono
#print axioms Uniform2754.BlockFold.entryMixVia_eq
#print axioms Uniform2754.BlockFold.fold_bound_via
