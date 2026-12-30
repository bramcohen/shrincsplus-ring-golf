import Uniform2752ReaderIssueChain

/-! ReaderIssueBuckets2752 §3. Starting with initialized heads, the
fresh-slot machine condition suffices to realize the reference
chains. The length and no-twin guards are discharged at each step. -/
namespace Uniform2752.Reuse.Mask.LogRows.Indexed
set_option autoImplicit false
variable {V K : Type} [DecidableEq K] (tag : V → K) (base : K → ℕ)

structure Writer (ref : List V) where
  start : Heap V
  init : Buckets start base (chain tag []) base
  commit : ∀ {xs x ys s ends}, ref = xs ++ x::ys →
    Buckets s base (chain tag xs) ends →
    (chain tag xs (tag x)).length < 256 → x ∉ xs →
    ∃ t p, Write s t (ends (tag x)) p x ∧ ∀ i, Away s p (base i) (chain tag xs i)

inductive Stores (initial : Heap V) : List V → Heap V → Prop where
  | nil : Stores initial [] initial
  | snoc {xs x s t ends p} : Stores initial xs s → Buckets s base (chain tag xs) ends →
      Write s t (ends (tag x)) p x → Stores initial (xs ++ [x]) t

variable {ref : List V} (a : Writer tag base ref)

include a in
theorem install (safe : Safe tag ref) :
    ∃ s ends, Stores tag base a.start ref s ∧ Buckets s base (chain tag ref) ends := by
  suffices ∀ (ys xs : List V) (u : Heap V) (tails : K → ℕ),
      ref = xs ++ ys → Stores tag base a.start xs u → Buckets u base (chain tag xs) tails →
      ∃ s ends, Stores tag base a.start ref s ∧ Buckets s base (chain tag ref) ends from
    this ref [] a.start base rfl .nil a.init
  intro ys
  induction ys with
  | nil =>
    intro xs u tails eq built b
    rw [List.append_nil] at eq
    subst xs
    exact ⟨u,tails,built,b⟩
  | cons x ys ih =>
    intro xs u tails eq built b
    obtain ⟨short,fresh⟩ := pending tag (xs := xs) (x := x) (ys := ys) (eq ▸ safe)
    obtain ⟨t,p,w,h⟩ := a.commit eq b short fresh
    have next := b.push tag w h
    rw [insert_chain] at next
    exact ih (xs ++ [x]) t _ (by simpa using eq) (.snoc built b w) next

end Uniform2752.Reuse.Mask.LogRows.Indexed
