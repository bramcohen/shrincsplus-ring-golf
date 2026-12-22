import Uniform2754LightScreenSigned

/-! UNTESTED. Failure: when the opening of a message is none.

`opening d r T m` binds `chosen d r T m`, the first salt found by the walk `ewalk` over the table `T`. The walk returns a salt only where the table has an answer (`ewalk_some`), so the opening is
none exactly when no salt is chosen (`opening_none_iff`). The sufficient condition for failure on the machine side is then one statement per supported draw: the machine answer is none whenever the walk
chooses no salt (`fail`). With a signer that returns none at none, the `lose` premise of `onPath_stateless` follows (`lose_of_fail`). That the machine returns none when the walk finds no salt (its retry loop
ends without a success, so its output is none because its exit is not a success) is not shown here. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open _root_.Alias29.Images _root_.Alias29.Contest _root_.Alias29.TableRun
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open scoped ENNReal Classical
noncomputable section

/-- UNTESTED. A salt returned by the walk has an answer in the table. -/
theorem ewalk_some {G Msg D : Type} [DecidableEq G] [DecidableEq Msg] (P : Prm G D) (m : Msg) (r0 : G)
    (V : G × Msg → Option D) (n i : Nat) (cache : G × Msg → Option (Option D)) {x : G}
    (h : (ewalk P m r0 V n i cache).1 = some x) : ∃ y, V (x,m) = some y := by
  induction n generalizing i cache with
  | zero => simp [ewalk] at h
  | succ n ih =>
    rcases hc : cache (P.line r0 i,m) with _ | c
    · rcases hv : V (P.line r0 i,m) with _ | y
      · simp only [ewalk,hc,hv] at h
        exact ih _ _ h
      · simp only [ewalk,hc,hv,Option.some.injEq] at h
        subst h
        exact ⟨y,hv⟩
    · simp only [ewalk,hc] at h
      exact ih _ _ h

/-- UNTESTED. The opening is none exactly when the walk chooses no salt. -/
theorem opening_none_iff (d : Dig) (r : Starts) (T : DigTab) (m : Message) :
    opening d r T m = none ↔ chosen d r T m = none := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp hne
    obtain ⟨y,hy⟩ := ewalk_some d m (r m) T d.T 0 _ (x := x) hx
    unfold opening at h
    rw [hx] at h
    simp [hy] at h
  · intro h
    unfold opening
    rw [h]
    rfl

/-- UNTESTED. The failure premise of `onPath_stateless` from the walk: the machine answer is none when the walk chooses no salt, and the signer returns none at none. -/
theorem lose_of_fail (G : Hash) (fib : FibTab) (sk : SecretKey) (d : Dig) (r : Starts) (T : DigTab)
    (sig : Message → Option (Salt × Answer) → Option Sig) (hsig : ∀ m, sig m none = none)
    (fail : ∀ m, chosen d r T m = none → answerAt (mergeH G fib T) sk m = none) :
    ∀ m, opening d r T m = none → sig m none = answerAt (mergeH G fib T) sk m :=
  fun m ho => (hsig m).trans (fail m ((opening_none_iff d r T m).mp ho)).symm

#print axioms ewalk_some
#print axioms opening_none_iff
#print axioms lose_of_fail
end
end Short2755.Primary.RootGame.Alias29.External.Projection
