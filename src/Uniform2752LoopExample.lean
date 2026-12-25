import Uniform2752LoopTape

/-! An example visit reads the current digest a second time. The
sampled loop always issues. Advancing that read by one salt violates
the read condition on the first attempt of a two-attempt loop. -/

namespace Uniform2752.Loop.Check
open ShrincsGolf OracleComp OracleComp.EvalDist RiscvZkvm.Rv64
open Alias29.Contest Alias29.Contest.SaltWire Alias29.SignRetry
open Uniform2754.Calls.Digest (Stage)
open Short2755.Primary.RootGame.Alias29.External.Projection (msg)
open scoped BigOperators
noncomputable section
set_option autoImplicit false
attribute [local irreducible] msg message index seed footprint
variable {s : MachineState} {m : Message} {top : ℕ}

def reread (m : Message) (d : Salt) : Job Unit Unit where
  select _ _ := some ()
  visit r a _ := hQuery (msg (r+d) m) >>= fun b => pure (if a = b then .inr () else .inl .first)

theorem footprint_iff (m : Message) (d r : Salt) (a : BitVec 256) (q : Query) :
    q ∈ footprint (liftM ((reread m d).visit r a ()) : OracleComp World (Stage ⊕ Unit)) ↔
      q = msg (r+d) m := by
  let k := fun b : BitVec 256 => (pure (if a = b then Sum.inr () else Sum.inl Stage.first) :
    OracleComp HashSpec (Stage ⊕ Unit))
  change q ∈ footprint (liftM (hQuery (msg (r+d) m) >>= k) : OracleComp World _) ↔ _
  simp only [← OracleComp.liftComp_eq_liftM, OracleComp.liftComp_bind]
  change q ∈ footprint ((liftM (World.query (.inr (msg (r+d) m))) : OracleComp World _) >>=
    fun v => liftM (k v)) ↔ _
  rw [mem_footprint_query_inr]
  simp [k]

theorem valid_reads (l : Loaded s m) (len : top ≤ 2^64) (h : Hash) :
    VisitReads (reread m 0) s top h := by
  intro n hn a p q hq _
  cases p
  rw [footprint_iff, add_zero] at hq
  exact ⟨top-(n+1), by omega, hq.trans (nonce_index l len h n hn)⟩

theorem future_rejected (l : Loaded s m) (h : Hash) :
    ¬ VisitReads (reread m 1) s 2 h := by
  intro hr
  let r := nonce (baseOf s h) 2 1
  obtain ⟨i,hi,e⟩ := hr 1 (by decide) 0 () (msg (r+1) m)
    ((footprint_iff _ _ _ _ _).mpr rfl) ⟨r+1,(message_eq l _).symm⟩
  have z : i = 0 := by omega
  subst i
  have cur : msg r m = index s h 0 :=
    nonce_index l (by decide : 2 ≤ 2^64) h 1 (by decide)
  have eq := e.trans cur.symm
  rw [message_eq l, message_eq l] at eq
  have same : r+1 = r := message_injective s eq
  have eq1 : (1:Salt) = 0 := add_left_cancel (same.trans (add_zero r).symm)
  exact (by decide +kernel : (1:Salt) ≠ 0) eq1

theorem reread_out (r : Salt) (v : BitVec 256) (h : Hash) (e : h (msg r m) = v) :
    evalWithAnswerFn h ((reread m 0).visit r v ()) = Sum.inr () := by
  change evalWithAnswerFn h (hQuery (msg (r+0) m) >>= fun b =>
    pure (if v = b then Sum.inr () else Sum.inl Stage.first)) = _
  rw [add_zero, evalWithAnswerFn_bind]
  change (if v = h (msg r m) then Sum.inr () else Sum.inl Stage.first) = _
  rw [e, if_pos rfl]

theorem selected {P A : Type} (j : Job P A) (l : Loaded s m) (len : top ≤ 2^64)
    (n : ℕ) (hn : n < top) (k : ℕ) (h : Hash) (fs : History P) (v : BitVec 256)
    (p : P) (a : A) (sel : j.select fs v = some p)
    (hv : evalWithAnswerFn (reveal s h (top - (n+1)) v)
      (j.visit (nonce (baseOf s h) top n) v p) = .inr a) :
    sampled s top (stepOf j m s top) n k (h,fs) v = .issue := by
  rw [sampled_visit j l len n hn]
  simp only [sel, hv]

theorem always_issues (l : Loaded s m) (len : top ≤ 2^64)
    (n : ℕ) (hn : n < top) (k : ℕ) (x : Hash × History Unit) (v : BitVec 256) :
    sampled s top (stepOf (reread m 0) m s top) n k x v = .issue := by
  obtain ⟨h,fs⟩ := x
  have eq : reveal s h (top - (n+1)) v (msg (nonce (baseOf s h) top n) m) = v := by
    rw [nonce_index l len h n hn]
    exact reveal_here _ _ _ _
  exact selected _ l len n hn k h fs v () () rfl (reread_out _ _ _ eq)

theorem rate_of_issue {S A : Type} [Fintype A] [Nonempty A] (visit : Visit S A) (slots : ℕ)
    (issues : ∀ n < top, ∀ k x v, visit n k x v = .issue) :
    AbsoluteRates visit (fun _ => True) top slots := by
  constructor
  · intro n hn k _ x _
    simp only [issues n hn, skipped]
    rw [Fintype.expect_const]
    norm_num
  · intro n hn k _ x _
    simp only [issues n hn, retried]
    rw [Fintype.expect_const]
    norm_num
  · intro n hn k _ x _ v
    rw [issues n hn]
    trivial

theorem current_rate (l : Loaded s m) (len : top ≤ 2^64) (slots : ℕ) :
    AbsoluteRates (sampled s top (stepOf (reread m 0) m s top)) (fun _ => True)
      top slots := by
  exact rate_of_issue _ slots (always_issues l len)

theorem current_bound (l : Loaded s m) :
    Pr[fun v : Option Unit => v.isNone = true | withRandomOracle
      (hQuery (seed s) >>= fun a => loop (reread m 0) m (start a) (2^25) 25 (2^25) 0 [])] ≤
      (1:ENNReal)/2^395 := by
  have len : 2^25 ≤ (2:ℕ)^64 := by decide +kernel
  refine (gives_up_le s _ m len le_rfl le_rfl (message_eq l) (fun _ _ => True)
    (fun _ => trivial) (fun _ => current_rate l len 25) (valid_reads l len)).trans ?_
  norm_num [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_pow]

#print axioms current_bound
#print axioms future_rejected
end
end Uniform2752.Loop.Check
