import Uniform2752ReaderIssueBucket

/-! ReaderIssueBuckets2752 §3. A labelled chain ends at the address
of its null link. The machine interface only describes actual link
and record observations, and the footprint of slot preparation and publication. -/
namespace Uniform2752.Reuse.Mask.LogRows.Indexed
set_option autoImplicit false

structure Heap (V : Type) where
  link : ℕ → Option ℕ
  record : ℕ → V

variable {V K : Type} {s t : Heap V} {q d p : ℕ} {xs : List V} {x : V}

inductive Contents (s : Heap V) : ℕ → List V → ℕ → Prop where
  | stop {q : ℕ} : s.link q = none → Contents s q [] q
  | more {q p d : ℕ} {x : V} {xs : List V} : s.link q = some p → s.record p = x →
      Contents s (p+28) xs d → Contents s q (x::xs) d

theorem Contents.scan (a : Contents s q (x::xs) d) :
    ∃ p, s.link q = some p ∧ s.record p = x ∧ Contents s (p+28) xs d := by
  cases a with
  | more link val tail => exact ⟨_,link,val,tail⟩

theorem Contents.saved (a : Contents s q xs d) (j : ℕ) :
    ∃ u, Contents s u (xs.drop j) d := by
  induction j generalizing q xs with
  | zero => exact ⟨q,a⟩
  | succ j ih =>
    cases xs with
    | nil => exact ⟨q,a⟩
    | cons x xs =>
      obtain ⟨_,_,_,tail⟩ := a.scan
      exact ih tail

/-- No link address of the old chain, including its terminal null,
uses the new slot. This only tests the allocated prefix. -/
def Away (s : Heap V) (p : ℕ) : ℕ → List V → Prop
  | q, [] => q ≠ p+28
  | q, _::ys => q ≠ p+28 ∧ ∀ i, s.link q = some i → Away s p (i+28) ys

theorem Away.head (h : Away s p q xs) : q ≠ p+28 := by
  cases xs with
  | nil => exact h
  | cons => exact h.1

theorem Contents.end_ne (a : Contents s q xs d) (h : Away s p q xs) : d ≠ p+28 := by
  induction a with
  | stop => exact h.head
  | more e _ _ ih => exact ih (h.2 _ e)

theorem Contents.prepared (a : Contents s q xs d) (null : s.link (p+28) = none)
    (fresh : d ≠ p+28) : Away s p q xs := by
  induction a with
  | stop => exact fresh
  | @more z i d y ys e _ _ ih =>
    constructor
    · intro hz
      rw [hz,null] at e
      cases e
    · intro j hj
      have eq := Option.some.inj (hj.symm.trans e)
      subst j
      exact ih fresh

structure Write (s t : Heap V) (d p : ℕ) (x : V) : Prop where
  record : t.record p = x
  commit : t.link d = some p
  tail : t.link (p+28) = none
  links : ∀ i, i ≠ d → i ≠ p+28 → t.link i = s.link i
  labels : ∀ i, i ≠ p → t.record i = s.record i

/-- The capped append routine sees an already prepared slot.
Its successful dispatch changes just the publishing link. -/
theorem Write.of_prepared (ready : s.record p = x) (nilLink : s.link (p+28) = none)
    (apart : d ≠ p+28) (commit : t.link d = some p)
    (links : ∀ i, i ≠ d → t.link i = s.link i)
    (labels : ∀ i, t.record i = s.record i) : Write s t d p x :=
  ⟨(labels p).trans ready,commit,(links _ apart.symm).trans nilLink,
    fun i h _ => links i h,fun i _ => labels i⟩

theorem Contents.updated (a : Contents s q xs d) {b : ℕ} (w : Write s t b p x)
    (null : s.link b = none) (free : Away s p q xs) :
    Contents t q (if d = b then xs ++ [x] else xs) (if d = b then p+28 else d) := by
  induction a with
  | @stop z e =>
    by_cases h : z = b
    · subst z
      rw [if_pos rfl, if_pos rfl]
      exact .more w.commit w.record (.stop w.tail)
    · rw [if_neg h, if_neg h]
      exact .stop ((w.links z h free.head).trans e)
  | @more z i d y ys e r _ ih =>
    have h : z ≠ b := by rintro rfl; rw [null] at e; cases e
    have tail := free.2 i e
    have ne : i ≠ p := fun eq => tail.head (congrArg (· + 28) eq)
    have l := (w.links z h free.head).trans e
    have v := (w.labels i ne).trans r
    specialize ih tail
    split <;> rename_i eq
    · simp only [if_pos eq] at ih
      exact .more l v ih
    · simp only [if_neg eq] at ih
      exact .more l v ih

structure Buckets (s : Heap V) (base : K → ℕ) (items : K → List V) (ends : K → ℕ) : Prop where
  holds : ∀ k, Contents s (base k) (items k) (ends k)
  apart : Function.Injective ends

theorem Contents.last_null (a : Contents s q xs d) : s.link d = none := by
  induction a with
  | stop e => exact e
  | more _ _ _ ih => exact ih

theorem Buckets.push [DecidableEq K] {base ends : K → ℕ} {items : K → List V}
    (tag : V → K) (a : Buckets s base items ends) (w : Write s t (ends (tag x)) p x)
    (free : ∀ i, Away s p (base i) (items i)) :
    Buckets t base (insert tag items x) (fun i => if tag x = i then p+28 else ends i) := by
  have fresh := fun i => (a.holds i).end_ne (free i)
  constructor
  · intro i
    have v := (a.holds i).updated w (a.holds (tag x)).last_null (free i)
    simpa only [a.apart.eq_iff, eq_comm, insert] using v
  · intro i j
    dsimp only
    split <;> split <;> rename_i hi hj
    · exact fun _ => hi.symm.trans hj
    · exact fun h => False.elim (fresh j h.symm)
    · exact fun h => False.elim (fresh i h)
    · exact fun e => a.apart e

end Uniform2752.Reuse.Mask.LogRows.Indexed
