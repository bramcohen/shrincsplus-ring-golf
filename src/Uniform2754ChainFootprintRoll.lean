import Uniform2754ChainPrefixProofSparseHigherRun

/-! On-demand transition checks. Keep the page at a chosen boundary,
    then ask for just the initial values used by opening. Rebuild the
    arguments from constructors before evaluating a page, so repeated
    requests have identical keys even when reached by different paths. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Roll
noncomputable section
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 20000000
set_option Elab.async false

def put (n : ℕ) (f : ℕ → Cell) : Cell :=
  match n with
  | 0 => f 0
  | j+1 => f (j+1)

theorem put_eq (n : ℕ) (f : ℕ → Cell) : put n f = f n := by
  cases n <;> rfl

def flag (v : Bool) (f : Bool → Cell) : Cell := if v then f true else f false

theorem flag_eq (v : Bool) (f : Bool → Cell) : flag v f = f v := by
  cases v <;> rfl

def remember (P : PartialPage) : PartialPage where
  kept i w := flag i fun i =>
    put w.k fun k => put w.x fun x => put w.y fun y => put w.z fun z =>
    put w.tx fun a => put w.ty fun b => put w.tz fun c =>
    P.kept i ⟨k,x,y,z,a,b,c⟩
  other i k r := flag i fun i => put k fun k => put r fun r => P.other i k r

theorem remember_eq (P : PartialPage) : remember P = P := by
  simp only [remember, put_eq, flag_eq]

variable (u n N : ℕ) (A : ℕ → Deck) (C : Switches) (b v : ℕ) (P : PartialPage)

def run : ℕ → PartialPage
  | 0 => remember P
  | d+1 =>
    let j := b-(d+1)
    remember (pad (Higher.advance u j n N (A j) C
      (raisePage (run d))) v)

theorem run_induction (d : ℕ) (R : ℕ → PartialPage → Prop)
    (start : R 0 P)
    (step : ∀ t, t < d → ∀ X, R t X →
      let j := b-(t+1)
      R (t+1) (pad (Higher.advance u j n N (A j) C (raisePage X)) v)) :
    R d (run u n N A C b v P d) := by
  induction d with
  | zero => rw [run, remember_eq]; exact start
  | succ d ih =>
    rw [run, remember_eq]
    exact step d (Nat.lt_succ_self _) _ (ih fun j hj => step j (Nat.lt_succ_of_lt hj))

#print axioms run_induction

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Roll

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Roll
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000

variable (u n N : ℕ) (b : Fin 11) (bits : ℕ) (A B : ℕ → Deck) (C : Switches)
  {P : PartialPage} {S : Sheet}
  (hu : Width u) (hn : n ≤ N) (a : ∀ j, j < b.val → Agrees (A j) N u j)
  (z : ∀ j, j < b.val → Agrees (B j) n u j) (h : Checks P S)
include hu hn a z h

theorem checkBatched (v d : ℕ) (hd : d ≤ b.val) :
    Checks (run u n N A C b.val v P d) (batchedRun u n b bits B C v S d) := by
  refine run_induction u n N A C b.val v P d
    (fun t X => Checks X (batchedRun u n b bits B C v S t)) h ?_
  intro t ht X ix
  have step := Higher.advanceOK u (b.val-(t+1)) n N (A (b.val-(t+1))) C _ hu hn
    (a _ (by omega)) (z _ (by omega)) (raiseOK ix) bits
  rw [batchedRun]
  exact padOK step v

theorem checkRun (d : ℕ) (hd : d ≤ b.val) :
    Checks (run u n N A C b.val 0 P d) (runSheet u n b bits B C S d) := by
  refine run_induction u n N A C b.val 0 P d
    (fun t X => Checks X (runSheet u n b bits B C S t)) h ?_
  intro t ht X ix
  have step := Higher.advanceOK u (b.val-(t+1)) n N (A (b.val-(t+1))) C _ hu hn
    (a _ (by omega)) (z _ (by omega)) (raiseOK ix) bits
  rw [runSheet]
  exact padOK step 0

#print axioms checkBatched
#print axioms checkRun

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Roll
