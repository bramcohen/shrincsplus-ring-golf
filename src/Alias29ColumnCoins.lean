import Alias29ColumnRandom
import Alias29ColumnEager
/- Private coins for the actual charged World program. The tape argument follows S2795.RedProjGame. -/
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899
open _root_.Alias29.Images _root_.Alias29.Contest
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
variable {α : Type}

def coinBound : OracleComp World α → ℕ :=
  OracleComp.construct (fun _ => 0) fun q _ next =>
    match q, next with
    | .inl n, next => max (n+1) (1 + Finset.univ.sup fun x : Fin (n+1) => next x)
    | .inr _, next => Finset.univ.sup fun x : BitVec 256 => next x

def execute (h : Hash) (tp : Coins) : OracleComp World α → ℕ → α :=
  OracleComp.construct (fun a _ => a) fun q _ next i =>
    match q, next with
    | .inl n, next => next (coin tp i n) (i+1)
    | .inr q, next => next (h q) i

theorem coinAgree (h : Hash) (p : OracleComp World α) (i : ℕ) (t u : Coins)
    (agree : ∀ j n, i ≤ j → t (j,n) = u (j,n)) : execute h t p i = execute h u p i := by
  induction p using OracleComp.inductionOn generalizing i with
  | pure a => rfl
  | query_bind q k ih =>
    cases q with
    | inl n =>
      have e : coin t i n = coin u i n := Fin.ext (by unfold coin;dsimp only;rw [agree i n le_rfl])
      change execute h t (k (coin t i n)) (i+1) = execute h u (k (coin u i n)) (i+1)
      rw [e]
      exact ih _ _ fun j n hj => agree j n (by omega)
    | inr q => exact ih _ i agree

theorem withCoins (h : Hash) (K : ℕ) (p : OracleComp World α) (i : ℕ) (hi : i + coinBound p ≤ K) :
    𝒮[simulateQ (fixed h) p] = 𝒮[TS K >>= fun tp => pure (execute h tp p i)] := by
  induction p using OracleComp.inductionOn generalizing i with
  | pure a =>
    rw [simulateQ_pure]
    exact (R97ProbBase.evalSPMF_bind_const_of_probFailure_zero (TS K) (by simp) _).symm
  | query_bind q k ih =>
    cases q with
    | inl n =>
      change i + max (n+1) (1 + Finset.univ.sup fun x : Fin (n+1) => coinBound (k x)) ≤ K at hi
      have hk : ∀ x : Fin (n+1), i+1+coinBound (k x) ≤ K := fun x => by
        have := Finset.le_sup (f:=fun x : Fin (n+1) => coinBound (k x)) (Finset.mem_univ x)
        omega
      rw [simulateQ_bind,simulateQ_spec_query]
      change 𝒮[(query (spec:=unifSpec) n : ProbComp (Fin (n+1))) >>= fun x => simulateQ (fixed h) (k x)] =
        𝒮[TS K >>= fun tp => pure (execute h tp (k (coin tp i n)) (i+1))]
      rw [←TS_absorb (i:=i) (n:=n) (by omega) (by omega)]
      unfold coinLaw
      simp only [map_eq_bind_pure_comp, bind_assoc, pure_bind, Function.comp]
      apply evalSPMF_bind_congr'
      intro x
      rw [ih x (i+1) (hk x)]
      apply evalSPMF_bind_congr'
      intro tp
      rw [coin_update,coinAgree h (k x) (i+1) (Function.update tp (i,n) x.val) tp ?_]
      intro j n' hj
      exact Function.update_of_ne (fun h => by have := congrArg Prod.fst h;simp at this;omega) _ _
    | inr q =>
      change i + (Finset.univ.sup fun x : BitVec 256 => coinBound (k x)) ≤ K at hi
      rw [simulateQ_bind,simulateQ_spec_query]
      change 𝒮[(pure (h q) : ProbComp (BitVec 256)) >>= _] = _
      rw [pure_bind]
      exact ih (h q) i ((Nat.add_le_add_left (Finset.le_sup
        (f:=fun x : BitVec 256 => coinBound (k x)) (Finset.mem_univ (show BitVec 256 from h q))) i).trans hi)
#print axioms withCoins
end
end Short2755.Primary.RootGame.Alias29.External.Projection
