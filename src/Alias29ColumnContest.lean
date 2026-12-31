import ShrincsGolf.Statements
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import VCVio.OracleComp.QueryTracking.QueryBound
namespace Alias29.Contest
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 21000
set_option maxHeartbeats 1200000
abbrev RCache := QueryCache HashSpec
def hQuery (q : Query) : OracleComp HashSpec (BitVec 256) := HashSpec.query q
noncomputable def extend (D : Finset Query) (c : RCache) (g : D → BitVec 256) : Hash :=
 fun r => (c r).getD (if h : r ∈ D then g ⟨r, h⟩ else 0)
theorem extend_update (D : Finset Query) (c : RCache) (g : D → BitVec 256)
  (q : Query) (hq : q ∈ D) (hc : c q = none) (v : BitVec 256) :
  extend D (c.cacheQuery q v) g = extend D c (Function.update g ⟨q, hq⟩ v) := by
 classical
 funext r
 by_cases e : q = r
 · subst r; simp [extend, QueryCache.cacheQuery, hc, hq]
 · by_cases hr : r ∈ D
   · have hn : (⟨r, hr⟩ : D) ≠ ⟨q, hq⟩ := fun he => e (congrArg Subtype.val he).symm
     simp [extend, QueryCache.cacheQuery, Function.update_of_ne (Ne.symm e), hr,
      Function.update_of_ne hn]
   · simp [extend, QueryCache.cacheQuery, Function.update_of_ne (Ne.symm e), hr]
@[instance_reducible]
noncomputable def tableSampler (D : Finset Query) : SampleableType (D → BitVec 256) := by
 classical exact inferInstance
noncomputable def tableDraw (D : Finset Query) : ProbComp (D → BitVec 256) :=
 @uniformSample _ (tableSampler D)
theorem absorb {D : Type} [Fintype D] [DecidableEq D] [SampleableType (D → BitVec 256)]
  {α : Type} (q : D) (f : (D → BitVec 256) → ProbComp α) :
  𝒮[do let v ← $ᵗ BitVec 256; let g ← $ᵗ (D → BitVec 256); f (Function.update g q v)] =
    𝒮[($ᵗ (D → BitVec 256)) >>= f] := by
 have h := evalSPMF_uniformSample_bind_update (R := BitVec 256) q
 have he := congrArg (fun m => m >>= fun t => 𝒮[f t]) h
 simpa only [evalSPMF_bind, evalSPMF_pure, bind_assoc, pure_bind] using he
abbrev Programs (sizes : Sizes) :=
 (p : Program) → Input sizes p → OracleComp HashSpec (Option (Output sizes p))
def machinePrograms (sub : Submission) : Programs sub.sizes :=
 fun p input => (·.output) <$> sub.run p input
def signingOracle {sizes : Sizes} (programs : Programs sizes) (sk : SecretKey) :
    QueryImpl (SigningSpec sizes) (WriterT (SigningLog sizes) (OracleComp World)) :=
 QueryImpl.withLogging fun msg => liftM (programs .sign (sk, msg))
def interact {sizes : Sizes} (programs : Programs sizes) (sk : SecretKey)
    (adv : Adversary sizes) (pk : PublicKey) :
    OracleComp World (Option (Forgery sizes) × SigningLog sizes) :=
 (simulateQ (QueryImpl.ofLift World (WriterT (SigningLog sizes) (OracleComp World)) +
   signingOracle programs sk) (adv pk)).run
def checkForgery {sizes : Sizes} (programs : Programs sizes) (pk : PublicKey)
    (log : SigningLog sizes) (forgery : Forgery sizes) : OracleComp HashSpec Bool := do
 let accepted ← programs .verify (forgery.message, pk, forgery.signature)
 return accepted.isSome && decide (¬ log.Contains forgery.message forgery.signature)
def game {sizes : Sizes} (programs : Programs sizes) (adv : Adversary sizes) :
    OracleComp World Bool := do
 let sk ← liftM ($ᵗ SecretKey : ProbComp SecretKey)
 let some pk ← liftM (programs .keygen sk) | return false
 let (final, log) ← interact programs sk adv pk
 let some forgery := final | return false
 let forged ← liftM (checkForgery programs pk log forgery)
 return decide log.WithinLifetime && forged
def experiment {sizes : Sizes} (programs : Programs sizes) (adv : Adversary sizes) :
    ProbComp (Bool × Nat) :=
 (simulateQ countedOracle (game programs adv)).run.run' ∅
theorem machine_signingOracle (sub : Submission) (sk : SecretKey) :
  signingOracle (machinePrograms sub) sk = sub.signingOracle sk := by
 unfold signingOracle Submission.signingOracle
 congr 1; funext msg
 simp only [machinePrograms, map_eq_pure_bind, liftM_bind, liftM_pure]
theorem machine_interact (sub : Submission) (sk : SecretKey)
  (adv : Adversary sub.sizes) (pk : PublicKey) :
  interact (machinePrograms sub) sk adv pk = sub.interact sk adv pk := by
 simp only [interact, Submission.interact, machine_signingOracle]
theorem machine_checkForgery (sub : Submission) (pk : PublicKey)
  (log : SigningLog sub.sizes) (forgery : Forgery sub.sizes) :
  checkForgery (machinePrograms sub) pk log forgery = sub.checkForgery pk log forgery := by
 simp only [checkForgery, Submission.checkForgery, machinePrograms, bind_map_left]
theorem machine_game (sub : Submission) (adv : Adversary sub.sizes) :
  game (machinePrograms sub) adv = sub.game adv := by
 simp only [game, Submission.game, machine_interact, machine_checkForgery,
  machinePrograms, liftM_map, bind_map_left]
 congr 1; funext sk; congr 1; funext run
 cases run.output with
 | none => rfl
 | some pk =>
    dsimp only; congr 1; funext result
    rcases result with ⟨final, log⟩
    cases final <;> rfl
theorem machine_experiment (sub : Submission) (adv : Adversary sub.sizes) :
  experiment (machinePrograms sub) adv = sub.securityExperiment adv := by
 simp only [experiment, Submission.securityExperiment, machine_game]
def shared : QueryImpl World (StateT (QueryCache HashSpec) ProbComp) :=
 unifFwdImpl HashSpec + HashSpec.randomOracle
def cut {ι α : Type} {spec : OracleSpec ι} (charge : spec.Domain → Nat)
    (program : OracleComp spec α) : Nat → OracleComp spec (Option α) :=
 OracleComp.construct
  (fun value _ => pure (some value))
  (fun q _ recur budget =>
    if charge q ≤ budget then
     (liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= fun answer =>
      recur answer (budget - charge q)
    else pure none) program
@[simp] theorem cut_pure {ι α : Type} {spec : OracleSpec ι} (charge : spec.Domain → Nat)
  (value : α) (budget : Nat) :
  cut charge (pure value) budget = pure (some value) := rfl
def runWithState {ι α σ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (charge : spec.Domain → Nat)
    (program : OracleComp spec α) (state : σ) : ProbComp (α × Nat × σ) :=
 (fun result => (result.1.1, Multiplicative.toAdd result.1.2, result.2)) <$>
  ((simulateQ (impl.withAddCost charge) program).run).run state
@[simp] theorem runWithState_pure {ι α σ : Type} {spec : OracleSpec ι}
    (impl : QueryImpl spec (StateT σ ProbComp)) (charge : spec.Domain → Nat)
    (value : α) (state : σ) :
    runWithState impl charge (pure value) state = pure (value, 0, state) := by
  simp [runWithState]
theorem runWithState_query {ι α σ : Type} {spec : OracleSpec ι}
  (impl : QueryImpl spec (StateT σ ProbComp)) (charge : spec.Domain → Nat)
  (q : spec.Domain) (next : spec.Range q → OracleComp spec α) (state : σ) :
  runWithState impl charge
    ((liftM (OracleSpec.query q) : OracleComp spec (spec.Range q)) >>= next) state =
   ((impl q).run state >>= fun step =>
     (fun result => (result.1, charge q + result.2.1, result.2.2)) <$>
      runWithState impl charge (next step.1) step.2) := by
 simp [runWithState, QueryImpl.withAddCost_apply,
  WriterT.run_bind, AddWriterT.run_addTell,
  WriterT.run_liftM, StateT.run_bind, StateT.run_map,
  bind_assoc, map_bind, Functor.map_map]
theorem runWithState_counted {α : Type} (program : OracleComp World α)
  (cache : QueryCache HashSpec) :
  (fun result => (result.1, result.2.1)) <$> runWithState shared hashCost program cache =
   (simulateQ countedOracle program).run.run' cache := by
 simp only [runWithState, countedOracle, shared, StateT.run'_eq, Functor.map_map]
 rfl
noncomputable def footprint {α : Type} (program : OracleComp World α) : Finset Query := by
 classical
 letI : DecidableEq Query := Classical.decEq Query
 exact OracleComp.construct (fun _ => ∅) (fun q _ tails =>
  let rest := Finset.univ.biUnion tails
  match q with
  | .inl _ => rest
  | .inr r => insert r rest) program
@[simp] theorem footprint_pure {α : Type} (a : α) : footprint (pure a) = ∅ := rfl
theorem mem_footprint_query_inl {α : Type} (coin : unifSpec.Domain)
  (k : World.Range (.inl coin) → OracleComp World α) (r : Query) :
  r ∈ footprint ((liftM (World.query (.inl coin)) : OracleComp World _) >>= k) ↔
    ∃ x, r ∈ footprint (k x) := by
 classical
 change r ∈ @Finset.biUnion _ _ (Classical.decEq Query) Finset.univ (fun v => footprint (k v)) ↔ _
 simp [Finset.mem_biUnion]
theorem mem_footprint_query_inr {α : Type} (q : Query)
  (k : World.Range (.inr q) → OracleComp World α) (r : Query) :
  r ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= k) ↔
    r = q ∨ ∃ x, r ∈ footprint (k x) := by
 classical
 change r ∈ @Insert.insert _ _ (@Finset.instInsert _ (Classical.decEq Query)) q
  (@Finset.biUnion _ _ (Classical.decEq Query) Finset.univ (fun v => footprint (k v))) ↔ _
 simp [Finset.mem_insert, Finset.mem_biUnion]
attribute [local irreducible] footprint
private theorem tail_mem {α : Type} (q : World.Domain) (k : World.Range q → OracleComp World α)
  (x : World.Range q) :
  footprint (k x) ⊆ footprint ((liftM (World.query q) : OracleComp World _) >>= k) := by
 intro r hr
 cases q with
 | inl coin => exact (mem_footprint_query_inl coin k r).mpr ⟨x, hr⟩
 | inr q => exact (mem_footprint_query_inr q k r).mpr (Or.inr ⟨x, hr⟩)
private theorem head_mem {α : Type} (q : Query) (k : World.Range (.inr q) → OracleComp World α) :
  q ∈ footprint ((liftM (World.query (.inr q)) : OracleComp World _) >>= k) :=
 (mem_footprint_query_inr q k q).mpr (Or.inl rfl)
def fixed (hash : Hash) : QueryImpl World ProbComp
 | .inl coin => query (spec := unifSpec) coin
 | .inr q => pure (hash q)
@[simp] theorem probFailure_tableDraw (D : Finset Query) :
    Pr[⊥ | tableDraw D] = 0 := by
  unfold tableDraw; simp
theorem tsum_probOutput_tableDraw (D : Finset Query) :
  ∑' g, Pr[= g | tableDraw D] = 1 := by
 rw [tsum_probOutput_eq_sub, probFailure_tableDraw, tsub_zero]
section FiniteTableProofs
attribute [local irreducible] tableDraw extend
theorem shared_eager {α : Type} (program : OracleComp World α) (D : Finset Query)
  (all : footprint program ⊆ D) (c : QueryCache HashSpec) :
  𝒮[(simulateQ shared program).run' c] =
    𝒮[do let g ← tableDraw D; simulateQ (fixed (extend D c g)) program] := by
 classical
 induction program using OracleComp.inductionOn generalizing c with
 | pure a =>
    apply evalSPMF_ext; intro y
    simp only [simulateQ_pure, StateT.run'_eq, StateT.run_pure, map_pure,
     probOutput_bind_eq_tsum, ENNReal.tsum_mul_right, tsum_probOutput_tableDraw, one_mul]
 | query_bind q k ih =>
    have htail (x : World.Range q) := (tail_mem q k x).trans all
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind, map_bind]
    change 𝒮[(shared q).run c >>= fun u => (simulateQ shared (k u.1)).run' u.2] = _
    cases q with
    | inl coin =>
       change 𝒮[((do let v ← query (spec := unifSpec) coin; pure (v, c)) : ProbComp _) >>= _] = _
       simp only [bind_assoc, pure_bind]
       trans 𝒮[do let v ← query (spec := unifSpec) coin; let g ← tableDraw D; simulateQ (fixed (extend D c g)) (k v)]
       · apply evalSPMF_bind_congr' _; intro v; exact ih v (htail v) c
       · rw [evalSPMF_bind_bind_swap]
         apply evalSPMF_bind_congr' _; intro g
         rw [simulateQ_bind, simulateQ_spec_query]; rfl
    | inr q =>
       have hq : q ∈ D := all (head_mem q k)
       change 𝒮[(HashSpec.randomOracle q).run c >>= _] = _
       rw [randomOracle.run_eq]
       simp only [simulateQ_bind, simulateQ_spec_query, fixed, pure_bind]
       cases hc : c q with
       | some v =>
          simp only [pure_bind]
          have h (g : D → BitVec 256) : extend D c g q = v := by simp [extend, hc]
          simp_rw [h]
          exact ih v (htail v) c
       | none =>
          simp only [bind_assoc, pure_bind]
          let f : (D → BitVec 256) → ProbComp α :=
           fun g => simulateQ (fixed (extend D c g)) (k (extend D c g q))
          trans 𝒮[do let v ← $ᵗ BitVec 256; let g ← tableDraw D; f (Function.update g ⟨q, hq⟩ v)]
          · apply evalSPMF_bind_congr' _; intro v
            rw [ih v (htail v) (c.cacheQuery q v)]
            apply evalSPMF_bind_congr' _; intro g
            have hval : extend D c (Function.update g ⟨q, hq⟩ v) q = v := by simp [extend, hc, hq]
            simp only [f, hval, extend_update D c g q hq hc v]
          · unfold tableDraw
            exact @absorb D _ _ (tableSampler D) α ⟨q, hq⟩ f
theorem shared_event_bound {α : Type} (p : OracleComp World α) (ep : α → Prop) (b : ENNReal)
  (hb : ∀ h, Pr[ep | simulateQ (fixed h) p] ≤ b) :
  Pr[ep | (simulateQ shared p).run' ∅] ≤ b := by
 classical
 let D := footprint p
 rw [← probEvent_evalSPMF, shared_eager p D (Finset.Subset.refl _), probEvent_evalSPMF,
  probEvent_bind_eq_tsum]
 calc
  ∑' g, Pr[= g | tableDraw D] * Pr[ep | simulateQ (fixed (extend D ∅ g)) p]
      ≤ ∑' g, Pr[= g | tableDraw D] * b :=
        ENNReal.tsum_le_tsum fun g => mul_le_mul' le_rfl (hb _)
  _ = (∑' g, Pr[= g | tableDraw D]) * b := ENNReal.tsum_mul_right
  _ ≤ 1 * b := mul_le_mul' tsum_probOutput_le_one le_rfl
  _ = b := one_mul b
end FiniteTableProofs
def count {α : Type} (program : OracleComp World α) : Nat → OracleComp World (α × Nat) :=
 OracleComp.construct (fun value used => pure (value, used)) (fun q _ recur used =>
  (liftM (World.query q) : OracleComp World (World.Range q)) >>= fun answer =>
   recur answer (used + hashCost q)) program
@[simp] theorem count_pure {α : Type} (value : α) (used : Nat) :
  count (pure value) used = pure (value, used) := rfl
theorem count_query {α : Type} (q : World.Domain) (next : World.Range q → OracleComp World α)
 (used : Nat) :
 count ((liftM (World.query q) : OracleComp World (World.Range q)) >>= next) used =
  (liftM (World.query q) : OracleComp World (World.Range q)) >>= fun answer =>
   count (next answer) (used + hashCost q) := rfl
theorem project_count {α : Type} (program : OracleComp World α) (cache : QueryCache HashSpec)
  (used : Nat) :
  (simulateQ shared (count program used)).run' cache =
   (fun result : α × Nat × QueryCache HashSpec => (result.1, used + result.2.1)) <$>
    runWithState shared hashCost program cache := by
 induction program using OracleComp.inductionOn generalizing cache used with
 | pure value => simp [count]
 | query_bind q next ih =>
    rw [count_query, simulateQ_bind, simulateQ_spec_query, StateT.run'_eq, StateT.run_bind,
     map_bind, runWithState_query, map_bind]
    apply bind_congr; intro step
    rw [Functor.map_map]
    change (simulateQ shared (count (next step.1) (used + hashCost q))).run' step.2 = _
    simpa only [Function.comp_apply, Nat.add_assoc] using ih step.1 step.2 (used + hashCost q)
theorem shared_count_eq_counted {α : Type} (program : OracleComp World α)
  (cache : QueryCache HashSpec) :
  (simulateQ shared (count program 0)).run' cache =
   (simulateQ countedOracle program).run.run' cache := by
 simpa only [project_count, Nat.zero_add] using runWithState_counted program cache
theorem counted_event_bound {α : Type} (p : OracleComp World α)
  (ep : α × Nat → Prop) (b : ENNReal)
  (hb : ∀ h, Pr[ep | simulateQ (fixed h) (count p 0)] ≤ b) :
  Pr[ep | (simulateQ countedOracle p).run.run' ∅] ≤ b := by
 rw [← shared_count_eq_counted p ∅]
 exact shared_event_bound (count p 0) ep b hb
abbrev runFixed {α : Type} (h : Hash) (p : OracleComp World α) (u : Nat) : ProbComp (α × Nat) :=
 simulateQ (fixed h) (count p u)
@[simp] theorem runFixed_pure {α : Type} (h : Hash) (a : α) (u : Nat) :
  runFixed h (pure a) u = pure (a, u) := rfl
theorem runFixed_query {α : Type} (h : Hash) (q : World.Domain)
  (k : World.Range q → OracleComp World α) (u : Nat) :
  runFixed h ((liftM (World.query q) : OracleComp World _) >>= k) u =
   fixed h q >>= fun v => runFixed h (k v) (u + hashCost q) := by
 change simulateQ (fixed h) ((liftM (World.query q) : OracleComp World _) >>= _) = _
 rw [simulateQ_bind, simulateQ_spec_query]; rfl
theorem runFixed_bind {α β : Type} (h : Hash) (p : OracleComp World α)
  (k : α → OracleComp World β) (u : Nat) :
  runFixed h (p >>= k) u = runFixed h p u >>= fun r => runFixed h (k r.1) r.2 := by
 induction p using OracleComp.inductionOn generalizing u with
 | pure a => simp [runFixed_pure]
 | query_bind q f ih =>
    rw [bind_assoc, runFixed_query, runFixed_query, bind_assoc]
    exact bind_congr fun v => ih v _
def calls {α : Type} (h : Hash) (p : OracleComp HashSpec α) : Nat :=
 OracleComp.construct (fun _ => 0) (fun q _ next => 1 + next (h q)) p
@[simp] theorem calls_pure {α : Type} (h : Hash) (a : α) : calls h (pure a) = 0 := rfl
@[simp] theorem calls_query (h : Hash) (q : Query) : calls h (HashSpec.query q) = 1 := rfl
@[simp] theorem calls_hQuery (h : Hash) (q : Query) : calls h (hQuery q) = 1 := rfl
theorem calls_bind {α β : Type} (h : Hash) (p : OracleComp HashSpec α)
  (k : α → OracleComp HashSpec β) :
  calls h (p >>= k) = calls h p + calls h (k (evalWithAnswerFn h p)) := by
 induction p using OracleComp.inductionOn with
 | pure a => simp [calls]
 | query_bind q f ih =>
    rw [bind_assoc, evalWithAnswerFn_bind]
    change 1 + calls h (f (h q) >>= k) =
     (1 + calls h (f (h q))) + calls h (k (evalWithAnswerFn h (f (h q))))
    rw [ih, Nat.add_assoc]
@[simp] theorem calls_map {α β : Type} (h : Hash) (f : α → β) (p : OracleComp HashSpec α) :
    calls h (f <$> p) = calls h p := by
  rw [map_eq_pure_bind, calls_bind]; simp [calls_pure]
theorem runFixed_liftM {α : Type} (h : Hash) (p : OracleComp HashSpec α) (u : Nat) :
  runFixed h (liftM p : OracleComp World α) u = pure (evalWithAnswerFn h p, u + calls h p) := by
 induction p using OracleComp.inductionOn generalizing u with
 | pure a => simp [calls, runFixed_pure]
 | query_bind q k ih =>
    rw [liftM_bind, evalWithAnswerFn_bind]
    change runFixed h ((liftM (World.query (.inr q)) : OracleComp World _) >>= _) u =
     pure (_, u + (1 + calls h (k (h q))))
    rw [runFixed_query]
    change (pure (h q) >>= _) = _
    rw [pure_bind, ih]
    simp [hashCost, Nat.add_assoc]; rfl
theorem runFixed_mono_cost {α : Type} (h : Hash) (p : OracleComp World α)
  (u : Nat) {r : α × Nat} (hr : r ∈ support (runFixed h p u)) : u ≤ r.2 := by
 induction p using OracleComp.inductionOn generalizing u with
 | pure a =>
   simp only [runFixed_pure, support_pure, Set.mem_singleton_iff] at hr
   subst hr; exact le_rfl
 | query_bind q k ih =>
   rw [runFixed_query, mem_support_bind_iff] at hr
   rcases hr with ⟨v, _, hv⟩
   exact le_trans (Nat.le_add_right u (hashCost q)) (ih v (u + hashCost q) hv)
theorem security_below_keygen_of {sizes : Sizes} (programs : Programs sizes) (K : Nat)
  (hkg : ∀ h sk, K ≤ calls h (programs .keygen sk))
  (adv : Adversary sizes) (Q : Nat) (hQ : Q < K) :
  Pr[fun r => r.1 = true ∧ r.2 ≤ Q | experiment programs adv] = 0 := by
 apply le_antisymm _ zero_le
 refine counted_event_bound (game programs adv) (fun r => r.1 = true ∧ r.2 ≤ Q) 0 fun h => ?_
 apply le_of_eq
 rw [probEvent_eq_zero_iff]
 intro r hr hwin
 change r ∈ support (runFixed h (game programs adv) 0) at hr
 unfold game at hr
 rw [runFixed_bind, mem_support_bind_iff] at hr
 obtain ⟨⟨sk, u0⟩, _, hr1⟩ := hr
 rw [runFixed_bind, runFixed_liftM, pure_bind] at hr1
 have h1 : K ≤ calls h (programs .keygen sk) := hkg h sk
 have hmono := runFixed_mono_cost h _ (u0 + calls h (programs .keygen sk)) hr1
 omega
#print axioms security_below_keygen_of
end Alias29.Contest
