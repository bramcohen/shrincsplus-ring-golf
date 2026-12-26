import KeygenTreeMoment

/-! Section 3.3. Price an adaptive tree one query at a time. A fresh
query averages over all answers. A repeated query still pays its full
block count and uses the recorded answer. A continuation can depend
on the result and on all answers already seen. -/

namespace Alias29.Contest.Adaptive
open ShrincsGolf OracleComp
open ShrincsGolfCandidate.S2795.Scheme (compBlocks)
open scoped BigOperators Classical
set_option autoImplicit false
noncomputable section
attribute [local irreducible] footprint

variable {α β : Type} (r : ℝ)

/-- Expected exponential charge, with a terminal weight for the rest
of the computation. The cache records exactly the answers in use. -/
def price (p : OracleComp HashSpec α) (w : α → RCache → ℝ) : RCache → ℝ :=
  OracleComp.construct (fun x => w x) (fun q _ next c =>
    r ^ q.blocks * match c q with
      | some v => next v c
      | none => 𝔼 v : BitVec 256, next v (c.cacheQuery q v)) p

@[simp] theorem done (x : α) (w : α → RCache → ℝ) (c : RCache) :
    price r (pure x) w c = w x c := rfl

theorem repeat_query (q : Query) (k : BitVec 256 → OracleComp HashSpec α)
    (w : α → RCache → ℝ) {c : RCache} {v : BitVec 256} (hit : c q = some v) :
    price r (hQuery q >>= k) w c = r ^ q.blocks * price r (k v) w c := by
  change r ^ q.blocks * (match c q with
    | some a => price r (k a) w c
    | none => 𝔼 a : BitVec 256, price r (k a) w (c.cacheQuery q a)) = _
  rw [hit]

theorem fresh_query (q : Query) (k : BitVec 256 → OracleComp HashSpec α)
    (w : α → RCache → ℝ) {c : RCache} (miss : c q = none) :
    price r (hQuery q >>= k) w c =
      r ^ q.blocks * 𝔼 a : BitVec 256, price r (k a) w (c.cacheQuery q a) := by
  change r ^ q.blocks * (match c q with
    | some a => price r (k a) w c
    | none => 𝔼 a : BitVec 256, price r (k a) w (c.cacheQuery q a)) = _
  rw [miss]

theorem bind (p : OracleComp HashSpec α) (k : α → OracleComp HashSpec β)
    (w : β → RCache → ℝ) (c : RCache) :
    price r (p >>= k) w c = price r p (fun a => price r (k a) w) c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure x => simp
  | query_bind q f ih =>
    change price r ((hQuery q >>= f) >>= k) w c =
      price r (hQuery q >>= f) (fun a => price r (k a) w) c
    rw [bind_assoc]
    cases h : c q with
    | some a => rw [repeat_query _ _ _ _ h, repeat_query _ _ _ _ h, ih]
    | none =>
      rw [fresh_query _ _ _ _ h, fresh_query _ _ _ _ h]
      simp only [ih]

/-- Carry a bound on the remaining charge backwards across a prefix.
The continuation may use all the cached answers from the prefix. -/
theorem mono (hr : 0 ≤ r) (p : OracleComp HashSpec α) (c : RCache)
    {w u : α → RCache → ℝ} (le : ∀ x h, w x h ≤ u x h) :
    price r p w c ≤ price r p u c := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure x => exact le _ _
  | query_bind q k ih =>
    change price r (hQuery q >>= k) w c ≤ price r (hQuery q >>= k) u c
    cases h : c q with
    | some a =>
      rw [repeat_query _ _ _ _ h, repeat_query _ _ _ _ h]
      exact mul_le_mul_of_nonneg_left (ih a c) (pow_nonneg hr _)
    | none =>
      rw [fresh_query _ _ _ _ h, fresh_query _ _ _ _ h]
      exact mul_le_mul_of_nonneg_left (Finset.expect_le_expect fun a _ => ih a _) (pow_nonneg hr _)

theorem bind_le (hr : 0 ≤ r) (p : OracleComp HashSpec α) (k : α → OracleComp HashSpec β)
    (c : RCache) {w : β → RCache → ℝ} {u : α → RCache → ℝ}
    (rest : ∀ x h, price r (k x) w h ≤ u x h) :
    price r (p >>= k) w c ≤ price r p u c := by
  rw [bind]
  exact mono r hr p c rest

/-- A second read always pays again, but can never take a branch
for two different answers. The continuation still sees the cached
value even if the first read used a fresh query. -/
theorem twice (q : Query) (k : BitVec 256 → BitVec 256 → OracleComp HashSpec α)
    (w : α → RCache → ℝ) {c : RCache} (miss : c q = none) :
    price r (hQuery q >>= fun a => hQuery q >>= k a) w c =
      r ^ (q.blocks + q.blocks) * 𝔼 v : BitVec 256, price r (k v v) w (c.cacheQuery q v) := by
  rw [fresh_query _ _ _ _ miss, pow_add, mul_assoc]
  refine congrArg (r ^ q.blocks * ·) ?_
  rw [Finset.mul_expect]
  apply Finset.expect_congr rfl
  intro v _
  exact repeat_query r q (k v) w (by simp [OracleSpec.QueryCache.cacheQuery])

/-- Exchange a fresh answer with its coordinate in a uniform table. -/
private def swapAt {X : Type} [DecidableEq X] (x : X) :
    BitVec 256 × (X → BitVec 256) ≃ BitVec 256 × (X → BitVec 256) where
  toFun z := (z.2 x, Function.update z.2 x z.1)
  invFun z := (z.2 x, Function.update z.2 x z.1)
  left_inv := by rintro ⟨a,g⟩; simp
  right_inv := by rintro ⟨a,g⟩; simp

private theorem resample {X : Type} [Fintype X] [DecidableEq X] (x : X)
    (f : (X → BitVec 256) → ℝ) :
    (𝔼 a : BitVec 256, 𝔼 g, f (Function.update g x a)) = 𝔼 g, f g := by
  have eq := Fintype.expect_equiv (swapAt x) (fun z => f (Function.update z.2 x z.1))
    (fun z => f z.2) (fun _ => rfl)
  rw [← Finset.univ_product_univ, Finset.expect_product, Finset.expect_product] at eq
  simpa using eq

/-- A terminal weight may read the return value. In particular at rate
one, this averages a charge stored in the result rather than charging
all queries of the computation. -/
theorem table_weight (p : OracleComp HashSpec α) (D : Finset Query)
    (covers : footprint (liftM p : OracleComp World α) ⊆ D) (c : RCache) (w : α → ℝ) :
    price r p (fun x _ => w x) c =
      𝔼 g, r ^ compBlocks (extend D c g) p * w (evalWithAnswerFn (extend D c g) p) := by
  induction p using OracleComp.inductionOn generalizing c with
  | pure a => simp
  | query_bind q k ih =>
    change footprint (liftM (hQuery q >>= k) : OracleComp World α) ⊆ D at covers
    simp only [← OracleComp.liftComp_eq_liftM, OracleComp.liftComp_bind] at covers
    change footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>=
      fun v => liftM (k v)) ⊆ D at covers
    have mem := mem_footprint_query_inr q (fun v => (liftM (k v) : OracleComp World α))
    have hq : q ∈ D := covers ((mem q).mpr (Or.inl rfl))
    have next (v : BitVec 256) : footprint (liftM (k v) : OracleComp World α) ⊆ D :=
      fun x hx => covers ((mem x).mpr (Or.inr ⟨v, hx⟩))
    change price r (hQuery q >>= k) _ c =
      𝔼 g, r ^ (q.blocks + compBlocks (extend D c g) (k (extend D c g q))) *
        w (evalWithAnswerFn (extend D c g) (k (extend D c g q)))
    simp only [pow_add, mul_assoc, ← Finset.mul_expect]
    cases hit : c q with
    | some v =>
      have atq (g : D → BitVec 256) : extend D c g q = v := by simp [extend, hit]
      rw [repeat_query _ _ _ _ hit, ih v (next v)]
      simp only [atq]
    | none =>
      rw [fresh_query _ _ _ _ hit]
      refine congrArg (r ^ q.blocks * ·) ?_
      let f (g : D → BitVec 256) :=
        r ^ compBlocks (extend D c g) (k (extend D c g q)) *
          w (evalWithAnswerFn (extend D c g) (k (extend D c g q)))
      refine Eq.trans ?_ (resample ⟨q, hq⟩ f)
      apply Finset.expect_congr rfl
      intro v _
      rw [ih v (next v)]
      apply Finset.expect_congr rfl
      intro g _
      have atq : extend D c (Function.update g ⟨q,hq⟩ v) q = v := by
        simp [extend, hit, hq]
      simp only [f, extend_update D c g q hq hit v, atq]

/-- The recursive price gives the exact exponential moment on any
covering table, even if later queries depend on earlier answers. -/
theorem table (p : OracleComp HashSpec α) (D : Finset Query)
    (covers : footprint (liftM p : OracleComp World α) ⊆ D) (c : RCache) :
    price r p (fun _ _ => 1) c =
      𝔼 g, r ^ compBlocks (extend D c g) p := by
  simpa using table_weight r p D covers c (fun _ => 1)

end
end Alias29.Contest.Adaptive

namespace Alias29.U2752.Keygen
open ShrincsGolf Alias29.Contest
set_option autoImplicit false

/-- The machine budget reduces to a calculation on the top-tree
program alone. Failure and success use the same three final blocks. -/
theorem Local.adaptive_iff {A : Type} {s : Submission} {b : Budget} {d : Plan A}
    {sk : SecretKey} (path : Local s b d sk) (fits : b.bound < CYCLE_LIMIT) :
    s.budgetMoment sk .keygen BUDGET_KEYGEN ≤ (2 : ENNReal)^COMPRESSION_TAIL_PARAMETER ↔
      Adaptive.price (blockRate BUDGET_KEYGEN) (d.tree sk) (fun _ _ => 1) ∅ ≤
        blockRate BUDGET_KEYGEN ^ 395260 := by
  let D := footprint (liftM (d.tree sk) : OracleComp World _)
  rw [path.budget_iff fits D (Finset.Subset.refl _), Adaptive.table _ _ D (Finset.Subset.refl _)]

#print axioms Adaptive.bind
#print axioms Adaptive.bind_le
#print axioms Adaptive.twice
#print axioms Adaptive.table_weight
#print axioms Adaptive.table
#print axioms Local.adaptive_iff
end Alias29.U2752.Keygen
