import Alias29ColumnLocalAction
import Alias29ColumnReply

/-! UNTESTED. `Local.OnPath` for the physical environment `physicalEnv G fib tp sign` over the merged table `mergeH G fib T`.

The coin steps, and the hash steps inside and outside a frame, need no premise: the physical fibre and the other-hash answer leave the state unchanged and are exactly
`rawReply` and `otherReply`. Only the signature step keeps a premise, and it is the on-path form: the signer `sign` agrees with `answerAt (mergeH G fib T) sk` at the
states that satisfy an invariant `Inv`, which holds at the start state and is kept by `sign`. With `Inv` always true this is the premise `law` of `realMirrors`; an
invariant is strictly weaker. The fixed data `G`, `fib`, `tp`, `sign` come before the draws `d`, `r`, `T`. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 310000
set_option maxRecDepth 2900
set_option exponentiation.threshold 10000
attribute [local irreducible] frame mergeH opening answerAt

/-- UNTESTED. The physical environment is on the path of every session from every state in the invariant, given only the on-path signer agreement. -/
theorem onPath_physical {S : Type} (G : Hash) (fib : FibTab) (tp : Coins)
    (sign : S → Message → Option (Salt × Answer) → Option Sig × S)
    (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab) (Inv : S → Prop)
    (law : ∀ s m, Inv s → (sign s m (opening d r T m)).1 = answerAt (mergeH G fib T) sk m)
    (keep : ∀ s m, Inv s → Inv (sign s m (opening d r T m)).2)
    (p : Session) :
    ∀ (i : ℕ) (s : S), Inv s →
      Local.OnPath (physicalEnv G fib tp sign) (mergeH G fib T) sk d r T p i s := by
  induction p using OracleComp.inductionOn with
  | pure x =>
    intro i s _
    simp only [Local.OnPath, OracleComp.construct_pure]
  | query_bind q f ih =>
    intro i s hs
    rcases q with (n|j)|m
    · unfold Local.OnPath
      rw [OracleComp.construct_query_bind]
      exact ih _ _ _ hs
    · unfold Local.OnPath
      rw [OracleComp.construct_query_bind]
      rcases hf : (physicalEnv G fib tp sign).frame j with _ | ⟨x,m⟩
      · simp only [hf]
        exact And.intro (otherReply G fib T j hf).symm (ih _ _ _ hs)
      · simp only [hf]
        exact And.intro (rawReply G fib T j hf).symm (ih _ _ _ hs)
    · unfold Local.OnPath
      rw [OracleComp.construct_query_bind]
      exact And.intro (law s m hs) (ih _ _ _ (keep s m hs))

/-- UNTESTED. With the invariant always true, the premise is the full signer agreement of `realMirrors`. -/
theorem onPath_physical_all {S : Type} (G : Hash) (fib : FibTab) (tp : Coins)
    (sign : S → Message → Option (Salt × Answer) → Option Sig × S)
    (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
    (law : ∀ s m, (sign s m (opening d r T m)).1 = answerAt (mergeH G fib T) sk m)
    (p : Session) (i : ℕ) (s : S) :
    Local.OnPath (physicalEnv G fib tp sign) (mergeH G fib T) sk d r T p i s :=
  onPath_physical G fib tp sign sk d r T (fun _ => True) (fun s m _ => law s m)
    (fun _ _ _ => trivial) p i s trivial

#print axioms onPath_physical
#print axioms onPath_physical_all
end
end Short2755.Primary.RootGame.Alias29.External.Projection
