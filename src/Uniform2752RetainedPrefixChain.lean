import Uniform2752RetainedPrefixWitness
import Uniform2752RetainedPrefixLinks
import Uniform2752RetainedPrefixLimits

/-! A chronological certificate uses only individual rows, comparisons
of the labels in two rows, and the static matching prices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
open Finset Contacts Donor
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

variable {I X : Type} [Fintype X] [DecidableEq X] {n q u : ℕ}
    (o : Fin u) (B : Finset (Fin q))
    (p : X → Interval) (pick : X → I → Fin q)
    (base : X → ℚ) (extra : X → X → ℚ)
    (order : Fin n → X) (D : Finset I)

local notation "v" => (fun t => p (order t))
local notation "l" => (fun t => pick (order t))

structure Chain : Prop where
  start : ∀ t, (v t).start ≤ (v t).finish
  finish : ∀ t, (v t).finish ≤ 45
  past : ∀ i ∈ D, ∀ r t, r < t → l r i = l t i → preceding (v r) (v t)
  positive : ∀ i ∈ D, ∀ t, (v t).continued = false → 0 < (v t).start
  linked : ∀ i ∈ D, ∀ t, (v t).continued = true →
      ((v t).start = 0 ∧ (v t).src = o.val ∧ l t i ∈ B ∧
        (∀ r < t, l r i ≠ l t i)) ∨
      ∃ r < t, l r i = l t i ∧ (v r).finish = (v t).start ∧ (v r).dst = (v t).src
  fixed : ∀ t, (v t).continued = true → ∀ i ∈ D, ∀ j ∈ D,
    (∀ r < t, l r j = l r i) → l t j = l t i
  inside : ∀ t, (v t).continued = false → ∀ j ∈ D, l t j ∈ B → ∃ r < t, l r j = l t j

structure Rates (u : ℕ) : Prop where
  fixed : ∀ t, (v t).continued = true → 1 / 2^((v t).finish-(v t).start) ≤ base (order t)
  positions : ∀ t, (v t).continued = false →
    (v t).src < 2049 ∧ ∃ R : Finset (Fin n), ∃ credit : X → ℚ,
    (∀ r ∈ R, r < t) ∧ (∀ j ∈ D, Set.InjOn (fun r => l r j) ↑R) ∧
    (∀ j ∈ D, ∀ r ∈ R, l t j ≠ l r j) ∧ (∀ y, 0 ≤ credit y) ∧
    (∀ j ∈ D, ∀ r < t, l r j = l t j →
      (∀ z, r < z → z < t → l z j ≠ l t j) →
      increment (v r) (v t) ≤ credit (order r) + extra (order t) (order r) * scale (v t)) ∧
    (Local.basicPrice u q (v t).start - R.card + ∑ y, credit y) / scale (v t) ≤ base (order t)

variable (pos : ∀ x, 0 ≤ base x) (nn : ∀ x y, 0 ≤ extra x y)

theorem chain_bound [Fintype I] (hw : u ≤ 2049) (width : 2 ≤ u) (hq : 0 < q)
    (tape : I → Fin q → Tape45 u) (dir : X → ℕ → Bool)
    (stamp : X → ℕ) (time : ∀ t, stamp (order t) = t.val)
    (same : ∀ i ∈ D, ∀ z, (tape i z).1 = o ↔ z ∈ B)
    (recover : ∀ i ∈ D, ∀ j ∈ D, tape i = tape j →
      (∀ t, l t i = l t j) → i = j)
    (read : ∀ t, ∀ i ∈ D, (v t).witness (walk45 hw (tape i (l t i))) (dir (order t)))
    (chain : Chain o B p pick order D)
    (rates : Rates p pick base extra order D u) :
    (D.card : ℚ) / Fintype.card (Fin q → Tape45 u) ≤
      share u q B.card * matchTotal
        (fun t => (requests o B p pick base extra pos nn order t).record.contact) univ := by
  let a := requests o B p pick base extra pos nn order
  refine intervals_matching hw o B tape p pick base extra pos nn order D width
    stamp time same recover (fun t => observe_of_witness hw (v t) D tape (l t)
      (dir (order t)) (chain.start t) (chain.finish t) (read t)) ?_
  intro t i hi
  refine ⟨release_compatible o B p a D stamp time i t chain.start
    (chain.past i hi) (chain.positive i hi t) (chain.linked i hi t),?_⟩
  cases h : (v t).continued with
  | true =>
    exact continued_limit o B p pick base extra pos nn order D t i hi h
      (chain.fixed t h i hi) (rates.fixed t h)
  | false =>
    obtain ⟨hz,R,c,early,inj,avoid,cn,pair,sum⟩ := rates.positions t h
    exact position_limit o B p pick base extra pos nn order D stamp time t i hq hz h R.card
      (pool_exclude a D t i R early (inj i hi) avoid)
      c cn (chain.inside t h) pair sum

#print axioms chain_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.LargePort.Retained.Prefix
