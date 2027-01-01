import HeavyPathScalar2752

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

theorem chain_start {n : ℕ} (s : ℕ → State)
    (B : Fin (n+1) → Block State) (x : Fin (n+1) → Amount)
    (one : ∀ z v, push v (B z) =
      singleState (s (z.val+1)) (scalar (atState v (s z.val)) (x z))) (u : PairVec) :
    (List.ofFn B).foldl push u =
      singleState (s (n+1)) ((List.ofFn x).foldl scalar (atState u (s 0))) := by
  rw [List.ofFn_succ,List.ofFn_succ,List.foldl_cons,List.foldl_cons,one]
  exact chain (fun k => s (k+1)) (fun i : Fin n => B i.succ) (fun i => x i.succ)
    (fun z v => one z.succ v) _

theorem terminal_single (s : State) (v : Amount) (g : Vec State) :
    pair (singleState s v) (g,0) = v.2 * g s := by
  simp [pair,dot,singleState,ite_mul]

variable {q : ℕ}

def scalarPrice (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ) (p : Rates) : ℚ :=
  let s := boundaryState k a r j
  let x := fun z => localRates p j z (physicalPath k a r j z)
  ((List.ofFn x).foldl scalar (initial k q (s 0),0)).2 *
    p.guard (decide (4 ≤ (s 11).2.val)) (s 11).1

theorem physical_cost (k : Fin 3) (a : Bucket q) (r : Ticket) (j : ℕ) (p : Rates) :
    costPath k q j p (physicalPath k a r j) = scalarPrice k a r j p := by
  let f := physicalPath k a r j
  let B := fun z => action p j z (f z)
  let x := fun z => localRates p j z (f z)
  change pair ((List.ofFn B).foldl push (start k q)) (terminal (schedule k j p)) = _
  rw [chain_start (n := 10) (boundaryState k a r j) B x (fun z v => act p j z (f z) v)]
  exact terminal_single _ _ (terminal (schedule k j p)).1

theorem middle_scalar (P : RateBook)
    (pos : ∀ k q b e j t h c, 0 ≤ (P k q b e j t).guard h c)
    (price : ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      let q := i+1
      let b := extra k q
      ∀ e ∈ endpoints false b, ∀ j ∈ Ico 26 36, ∀ (a : Bucket q) (r : Ticket),
        deepAt j k q a r → allowed (physical k q) a r →
        prob q (onPath k q j (physicalPath k a r j)) ≤
          ∑ t, scalarPrice k a r j (P k q b e j t))
    (budget : Bounds (ticks (plansOf P))) :
    ∀ k i, i ∈ range 98 → live k i → i+1 < 46 →
      W k (i+1) * (∑ j ∈ Ico 26 36, prob (i+1) (fun a r =>
        deepAt j k (i+1) a r ∧ allowed (physical k (i+1)) a r)) ≤ midPrice k (i+1) := by
  refine middle_of_rates P pos ?_ budget
  intro k i hi hl hq q' b e he j hj a r deep ok
  simp_rw [physical_cost]
  exact price k i hi hl hq e he j hj a r deep ok

#print axioms chain_start
#print axioms terminal_single
#print axioms physical_cost
#print axioms middle_scalar
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.MiddleBook
