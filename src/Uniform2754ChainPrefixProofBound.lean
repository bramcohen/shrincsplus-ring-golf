import Uniform2754ChainPrefixProofActivation
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


def Safe (xs : List Half) := ∀ p ∈ xs, 0 ≤ p
def Below (xs ys : List Half) :=
  ∀ F : ℕ → ℕ → ℚ, (∀ a l, 0 ≤ F a l) → ∀ a l, schedule xs F a l ≤ schedule ys F a l

theorem visitMono {p q : Half} (hp : 0 ≤ p) (h : p ≤ q)
    {F G : ℕ → ℕ → ℚ} (hF : ∀ a l, 0 ≤ F a l) (le : ∀ a l, F a l ≤ G a l)
    (a l : ℕ) : visit p F a l ≤ visit q G a l := by
  exact add_le_add (add_le_add (le _ _) (mul_le_mul h.1 (le _ _) (hF _ _) (hp.1.trans h.1)))
    (mul_le_mul h.2 (le _ _) (hF _ _) (hp.2.trans h.2))

theorem visitPos {p : Half} (hp : 0 ≤ p) {F : ℕ → ℕ → ℚ} (hF : ∀ a l, 0 ≤ F a l)
    (a l : ℕ) : 0 ≤ visit p F a l :=
  add_nonneg (add_nonneg (hF _ _) (mul_nonneg hp.1 (hF _ _))) (mul_nonneg hp.2 (hF _ _))

theorem runMono {xs : List Half} (s : Safe xs) {F G : ℕ → ℕ → ℚ}
    (hF : ∀ a l, 0 ≤ F a l) (le : ∀ a l, F a l ≤ G a l) :
    ∀ a l, schedule xs F a l ≤ schedule xs G a l := by
  induction xs generalizing F G with
  | nil => exact le
  | cons p ps ih =>
    have u := s p (by simp)
    exact ih (fun q h => s q (List.mem_cons_of_mem _ h)) (visitPos u hF) (visitMono u le_rfl hF le)

theorem push {p q : Half} {xs ys : List Half} (hp : 0 ≤ p) (h : p ≤ q)
    (s : Safe xs) (m : Below xs ys) : Below (p::xs) (q::ys) := by
  intro F hF a l
  exact (runMono s (visitPos hp hF) (visitMono hp h hF (fun _ _ => le_rfl)) a l).trans
    (m _ (visitPos (hp.trans h) hF) a l)

theorem exchange {xs ys zs : List Half} (p : xs.Perm ys) (h : Below ys zs) : Below xs zs := by
  intro F f a l
  rw [reorder p]
  exact h F f a l

theorem attach {xs ys rs ts : List Half} (s : Safe xs) (st : Safe ts)
    (h : Below xs ys) (k : Below rs ts) : Below (xs ++ rs) (ys ++ ts) := by
  have app (x y : List Half) (F) : schedule (x ++ y) F = schedule y (schedule x F) := by
    induction x generalizing F with
    | nil => rfl
    | cons _ _ ih => exact ih _
  have pos (x : List Half) (sx : Safe x) (F : ℕ → ℕ → ℚ) (hf : ∀ a l, 0 ≤ F a l) :
      ∀ a l, 0 ≤ schedule x F a l := by
    induction x generalizing F with
    | nil => exact hf
    | cons p ps ih =>
      exact ih (fun q h => sx q (List.mem_cons_of_mem _ h)) _ (visitPos (sx p (by simp)) hf)
  intro F f a l
  rw [app,app]
  have sw : (ys ++ ts).Perm (ts ++ ys) := List.perm_append_comm
  have swap : (xs ++ ts).Perm (ts ++ xs) := List.perm_append_comm
  exact (k _ (pos xs s F f) a l).trans (by
    rw [←app,←app,reorder swap,reorder sw,app,app]
    exact h _ (pos ts st F f) a l)

#print axioms attach
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
