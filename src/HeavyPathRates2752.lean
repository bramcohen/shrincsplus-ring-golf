import HeavyPathCover2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000

open Contacts Paths Batch MiddleBand
open _root_.Uniform2752.Heavy.Middle
open _root_.Alias29.Digest (Ticket)

attribute [local irreducible] Finset.univ

theorem cost_nn (k : Fin 3) (q j : ℕ) (p : Rates) (f : Timeline)
    (pos : ∀ b c, 0 ≤ p.guard b c) : 0 ≤ costPath k q j p f := by
  have mono (ls : List (Block State)) (ok : ∀ b ∈ ls, Good b)
      (t : Vec State × Vec State) (ht : 0 ≤ t) : 0 ≤ ls.foldr pull t := by
    induction ls with
    | nil => exact ht
    | cons b ls ih =>
      have lt := ih (fun w hw => ok w (List.mem_cons_of_mem _ hw))
      have h := pull_mono b (ok b (by simp)) lt
      have zero : pull b (0,0) = (0,0) := by simp [pull,right]
      exact (le_of_eq zero.symm).trans h
  unfold costPath path
  rw [fold]
  have nn : 0 ≤ terminal (schedule k j p) := ⟨fun i => pos _ _,le_rfl⟩
  have le := mono (List.ofFn fun i => ((schedule k j p).stages i (f i)).action)
    (by intro b hb; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hb; exact action_good p j i (f i))
    _ nn
  have h := pair_mono _ (start_nn k q) le
  simpa [pair,dot] using h

abbrev RateBook := Fin 3 → ℕ → Bool → ℕ → ℕ → Bool → Rates

def plansOf (P : RateBook) : Plans Entry :=
  fun k q b e j t => schedule k j (P k q b e j t)

def LocalPrice (P : RateBook) : Prop :=
  ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
    let q := i+1
    let b := extra k q
    ∀ e ∈ endpoints false b, ∀ j ∈ Ico 26 36, ∀ (a : Bucket q) (r : Ticket),
      deepAt j k q a r → allowed (physical k q) a r →
      prob q (onPath k q j (physicalPath k a r j)) ≤
        ∑ t, costPath k q j (P k q b e j t) (physicalPath k a r j)

theorem cover_of_local (P : RateBook)
    (pos : ∀ k q b e j t h c, 0 ≤ (P k q b e j t).guard h c) (price : LocalPrice P) :
    Covers (plansOf P) := by
  intro k i hi hl hq q b e he j hj
  apply path_cover k q j b e (P k q b e j)
  intro f
  by_cases yes : ∃ a r, onPath k q j f a r
  · obtain ⟨a,r,deep,ok,rfl⟩ := yes
    exact price k i hi hl hq e he j hj a r deep ok
  have empty (a : Bucket q) (r : Ticket) : Masks.ind (onPath k q j f a r) = 0 :=
    if_neg fun h => yes ⟨a,r,h⟩
  have zero : prob q (onPath k q j f) = 0 := by simp [prob,empty,avg]
  rw [zero]
  exact sum_nonneg fun t _ => cost_nn k q j _ f (pos k q b e j t)

theorem middle_of_rates (P : RateBook)
    (pos : ∀ k q b e j t h c, 0 ≤ (P k q b e j t).guard h c)
    (price : LocalPrice P) (budget : Bounds (ticks (plansOf P))) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      W k (i+1) * (∑ j ∈ Ico 26 36, prob (i+1) (fun a r =>
        deepAt j k (i+1) a r ∧ allowed (physical k (i+1)) a r)) ≤ midPrice k (i+1) :=
  middle_of_plans _ (cover_of_local P pos price) budget

#print axioms cost_nn
#print axioms cover_of_local
#print axioms middle_of_rates
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
