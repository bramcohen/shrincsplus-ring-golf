import Uniform2752LargeFirstRoute
import Uniform2752LargeFirstWord
import Uniform2752InteriorBandEndsProfile

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
open Finset Contacts Paths Batch Contacts.Sieve.Large Contacts.Sieve.Small
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 12000

theorem choices_congr {X : Type} (w : X → ℕ) (n c : ℕ) (s : Finset X)
    (a b : List X → ℚ)
    (eq : ∀ xs, (∀ x ∈ xs, 0 < w x) → a xs = b xs) :
    choices w n c s a = choices w n c s b := by
  induction n generalizing c s a b with
  | zero => exact eq [] (by simp)
  | succ n ih =>
    rw [choices,choices]
    refine sum_congr rfl fun x _ => ?_
    rcases Nat.eq_zero_or_pos (w x) with h|h
    · simp [h]
    · refine congrArg (_ * ·) (ih _ _ _ _ ?_)
      intro xs pos
      exact eq (x :: xs) (by simpa using And.intro h pos)

theorem pair_unique {X : Type} {p : X → X → Prop} {xs : List X}
    (rel : xs.Pairwise p) (a b : X) (ha : a ∈ xs) (hb : b ∈ xs)
    (left : ¬ p a b) (right : ¬ p b a) : a = b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    obtain ⟨all,tail⟩ := List.pairwise_cons.mp rel
    rcases List.mem_cons.mp ha with rfl|ta <;> rcases List.mem_cons.mp hb with rfl|tb
    · rfl
    · exact (left (all _ tb)).elim
    · exact (right (all _ ta)).elim
    · exact ih tail ta tb

theorem near_unique {xs : List Arc} (e : Enumerated xs) {x y : Arc}
    (hx : x ∈ xs) (hy : y ∈ xs) (nx : Large.Direct.near x) (ny : Large.Direct.near y) : x = y := by
  have a := (Large.Profile.edge x (e.valid x hx)).2.1.mp nx
  have b := (Large.Profile.edge y (e.valid y hy)).2.1.mp ny
  exact pair_unique e.increasing x y hx hy
    (fun h => (a.trans b.symm).not_lt h.2) (fun h => (b.trans a.symm).not_lt h.2)

theorem interior_price {q : ℕ} (f : FrameOf) (p : Tapes (Fin q)) (t : ℕ)
    (xs : List Arc) (n c : ℕ) :
    routePrice f p t xs n c =
      choices (fun x => (part (gaps xs.toFinset) x).card) n c (occupied f p t)
        (fun ys => if ∀ y ∈ ys, inside y then markerPrice f p t xs ys else 0) := by
  apply choices_congr
  intro ys pos
  refine (if_pos ?_).symm
  intro y hy
  by_contra outside
  have h := pos y hy
  simp [part,outside] at h


def nearTag (xs : List Arc) := Large.Profile.tag Large.Direct.near xs.toFinset

theorem near_age {xs : List Arc} (e : Enumerated xs) {x : Arc}
    (hx : x ∈ xs) (nx : Large.Direct.near x) : nearTag xs = x.1.val+1 := by
  have eq : xs.toFinset.filter Large.Direct.near = {x} := by
    ext y
    rw [mem_filter,List.mem_toFinset,mem_singleton]
    exact ⟨fun h => near_unique e h.1 hx h.2 nx,by rintro rfl; exact ⟨hx,nx⟩⟩
  simp [nearTag,Large.Profile.tag,eq]

theorem near_limit {xs : List Arc} (e : Enumerated xs) : nearTag xs ≤ 6 := by
  by_cases h : ∃ x ∈ xs.toFinset, Large.Direct.near x
  · obtain ⟨x,hx,nx⟩ := h
    rw [near_age e (List.mem_toFinset.mp hx) nx]
    omega
  · rw [nearTag,(Large.Profile.zero _ _).mpr h]
    decide

def nearPrice (p : Change → ℚ) (xs : List Arc) (j : ℕ) :=
  if nearTag xs = 0 then p .normal else quote p (nearTag xs) j

theorem near_average (p : Change → ℚ) {xs : List Arc} (e : Enumerated xs)
    {x : Arc} (hx : x ∈ xs) (nx : Large.Direct.near x) (j : ℕ) :
    nearPrice p xs j = (∑ w, p (readWord (x.1.val+1) j w)) /
      (Fintype.card (Fin (x.1.val+1+1) → Bool) : ℚ) := by
  rw [nearPrice,near_age e hx nx,if_neg (Nat.succ_ne_zero _),word_average]

#print axioms near_average
#print axioms near_unique
#print axioms interior_price
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.FirstCover
