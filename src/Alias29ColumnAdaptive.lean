import Alias29ColumnSplit
import Alias29ColumnSplitGame
import Alias29ColumnCoins
import Alias29ColumnReply
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
noncomputable section
set_option exponentiation.threshold 10000
set_option maxHeartbeats 750000
set_option maxRecDepth 7000
section
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
section
attribute [local irreducible] frame msg tab

def stitch {Q A Y : Type} (read : Q → Option A) (g h : Q → Y) (q : Q) :=
  if (read q).isSome then h q else g q

theorem stitch_merge {Q A X Y : Type} (read : Q → Option A) (g h : Q → Y)
    (fib : A × X → Y) (T : A → X) :
    stitch read g (overlay read h fib T) = overlay read g fib T := by
  funext q
  unfold stitch overlay
  cases read q <;> rfl

theorem stitch_left {Q A Y : Type} [DecidableEq Q] (read : Q → Option A) (g h : Q → Y)
    {q : Q} (e : read q = none) (v : Y) :
    Function.update (stitch read g h) q v = stitch read (Function.update g q v) h := by
  funext p
  by_cases d : p = q
  · subst p
    simp [stitch,e]
  · simp only [Function.update_of_ne d,stitch]

theorem stitch_right {Q A Y : Type} [DecidableEq Q] (read : Q → Option A) (g h : Q → Y)
    {q : Q} (e : read q ≠ none) (v : Y) :
    Function.update (stitch read g h) q v = stitch read g (Function.update h q v) := by
  funext p
  by_cases d : p = q
  · subst p
    simp [stitch,e,Option.isSome_iff_ne_none]
  · simp only [Function.update_of_ne d,stitch]

#print axioms stitch_right
end

attribute [local irreducible] frame msg tab

def splice (g h : Hash) : Hash := @stitch Query (Counter92.Salt × Message) (BitVec 256)
  frame (fun q => g q) (fun q => h q)
#print axioms splice
end

section
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
attribute [local irreducible] frame msg tab

theorem splice_left (g h : Hash) {q : Query} (e : frame q = none) (v : BitVec 256) :
    Function.update (splice g h) q v = splice (Function.update g q v) h :=
  @stitch_left Query (Counter92.Salt × Message) (BitVec 256) _ frame (fun q => g q) (fun q => h q) q e v
theorem splice_right (g h : Hash) {q : Query} (e : frame q ≠ none) (v : BitVec 256) :
    Function.update (splice g h) q v = splice g (Function.update h q v) :=
  @stitch_right Query (Counter92.Salt × Message) (BitVec 256) _ frame (fun q => g q) (fun q => h q) q e v

#print axioms splice_right
end

section
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
attribute [local irreducible] frame msg tab

theorem splice_merge (g h : Hash) (fib : FibTab) (T : DigTab) :
    splice g (mergeH h fib T) = mergeH g fib T :=
  by
    funext q
    cases e : frame q with
    | none =>
      rw [otherReply _ _ _ _ e]
      unfold splice stitch
      rw [e]
      rfl
    | some key =>
      rw [rawReply _ _ _ _ e]
      unfold splice stitch
      rw [e]
      exact rawReply h fib T q e
#print axioms splice_merge
end

section
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
attribute [local irreducible] frame msg tab

def doubled (S : ProbComp Hash) : ProbComp Hash :=
  S >>= fun g => S >>= fun h => pure (splice g h)
theorem absorbs_double {D : Finset Query} {S : ProbComp Hash} (s : HashAbsorbs D S) :
    HashAbsorbs D (doubled S) := by
  intro q hq γ k
  simp only [doubled,bind_assoc,pure_bind]
  cases e : frame q with
  | none =>
    simp only [splice_left _ _ e]
    exact s q hq γ (fun g => S >>= fun h => k (splice g h))
  | some key =>
    have h : frame q ≠ none := fun he => Option.some_ne_none _ (e.symm.trans he)
    simp only [splice_right _ _ h]
    rw [swap2]
    apply evalSPMF_bind_congr'
    intro g
    exact s q hq γ (fun h => k (splice g h))
#print axioms absorbs_double
end

section
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
def chargedGame (a : Player) := count (game (machinePrograms candidate) a) 0

theorem split_all (dec : BitVec 256 → Option Answer) (D : Finset Query) (a : Player)
    (ok : Experiment.domain (machinePrograms candidate) a ⊆ D) :
    𝒮[experiment (machinePrograms candidate) a] =
      𝒮[tableDraw D >>= fun g => SF dec >>= fun fib => ST dec >>= fun T =>
        TS (coinBound (chargedGame a)) >>= fun tp =>
          pure (execute (mergeH (extend D ∅ g) fib T) tp (chargedGame a) 0)] := by
  rw [through dec D a ok]
  simp only [SH,bind_assoc,pure_bind]
  apply evalSPMF_bind_congr'
  intro g
  apply evalSPMF_bind_congr'
  intro fib
  apply evalSPMF_bind_congr'
  intro T
  exact withCoins _ _ (chargedGame a) 0 (Nat.zero_add _).le
#print axioms split_all
end

open ShrincsGolfCandidate.Bgs4.Ext2899
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
attribute [local irreducible] frame msg tab footprint

variable (choose : Hash → BitVec 256 → Option Answer) (D : Finset Query)
theorem adapted (g : Hash) {γ : Type} (k : Hash → ProbComp γ)
    (hk : ∀ h h', (∀ q ∈ D, h q = h' q) → 𝒮[k h] = 𝒮[k h']) :
    𝒮[tableDraw D >>= fun h => k (splice g (extend D ∅ h))] =
    𝒮[SF (choose g) >>= fun fib => ST (choose g) >>= fun T => k (mergeH g fib T)] := by
  have eq (h h' : Hash) (e : ∀ q ∈ D, h q = h' q) : 𝒮[k (splice g h)] = 𝒮[k (splice g h')] := by
    apply hk
    intro q hq
    unfold splice stitch
    split
    · exact e q hq
    · rfl
  rw [hash_split (choose g) D (fun h => k (splice g h)) eq]
  simp only [splice_merge]
  exact R97ProbBase.evalSPMF_bind_const_of_probFailure_zero _ (probFailure_tableDraw D) _

theorem adaptive (a : Player) (ok : Experiment.domain (machinePrograms candidate) a ⊆ D) :
    𝒮[experiment (machinePrograms candidate) a] =
      𝒮[tableDraw D >>= fun g => SF (choose (extend D ∅ g)) >>= fun fib =>
        ST (choose (extend D ∅ g)) >>= fun T =>
        TS (coinBound (chargedGame a)) >>= fun tp =>
          pure (execute (mergeH (extend D ∅ g) fib T) tp (chargedGame a) 0)] := by
  let p := chargedGame a
  let k := fun h => simulateQ (fixed h) p
  have hk : ∀ h h' : Hash, (∀ q ∈ D, h q = h' q) → 𝒮[k h] = 𝒮[k h'] := by
    intro h h' e
    unfold k
    rw [agree p h h' (fun q hq => e q (ok hq))]
  rw [experiment,← shared_count_eq_counted,shared_eager _ D ok]
  have e := absorbs_unique (absorbs_tableDraw D) (absorbs_double (absorbs_tableDraw D)) k hk
  simp only [doubled,bind_assoc,pure_bind] at e
  refine e.trans ?_
  apply evalSPMF_bind_congr'
  intro g
  refine (adapted choose D (extend D ∅ g) k hk).trans ?_
  apply evalSPMF_bind_congr'
  intro fib
  apply evalSPMF_bind_congr'
  intro T
  exact withCoins _ _ p 0 (Nat.zero_add _).le
#print axioms adaptive
end
end Short2755.Primary.RootGame.Alias29.External.Projection
