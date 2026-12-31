import Alias29ExternalRetry
namespace Short2755.Primary.RootGame.Alias29.External.Search
open Windows RateAudit Finset Counter92
open ShrincsGolfCandidate.CodeW
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 16000
set_option exponentiation.threshold 10000
open Census _root_.Alias29.Digest Batch RetryBudget
variable (u : Key) {S : Type} (update : S → Answer → Option S)
def accepted (f : Answer → ℚ) := umean (External.live u.m u.t) (fun x => f x.val)
theorem success (f : Answer → ℚ) :
    umean Answer (fun x => if check u.m u.t x then f x else 0) =
      odds u.m * accepted u f := by
  rw [accepted,External.live,filterMean (fun x => check u.m u.t x = true) f,unit]
  rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ (pos _).ne']

theorem conditional (f : Answer → ℚ) (n : ℕ) (s : S) (k : ℕ) :
    scan u update f n s k = prob u update n s k * accepted u f := by
  unfold prob
  induction n generalizing s k with
  | zero => rw [scan,scan,zero_mul]
  | succ n ih =>
    cases k with
    | zero => rw [scan,scan,zero_mul]
    | succ k =>
      rw [scan,scan,umean_add,umean_add,success,unit,add_mul]
      refine congrArg (fun z => odds u.m * accepted u f + z) ?_
      rw [←umean_mul_right]
      apply umean_congr
      intro x
      split
      · rw [zero_mul]
      · exact ih _ _

abbrev Cache := Finset (_root_.Alias29.S2 (Fin 512))
def remember (s : Cache) (x : Answer) : Option Cache :=
  let p := (read x).1
  if p.2.2 ∈ s then none
  else some (if p ∈ u.m.a ∨ p.2 ∈ u.m.b then s
    else if p.2.2 ∈ u.m.c then insert p.2.2 s else s)

def tries := prob u (remember u) (2^26) ∅ 26
theorem retries (n : ℕ) (hn : n ≤ 2^41) :
    1-(tries u)^n ≤ 1/2^348 := batch u (remember u) ∅ n hn

theorem same (f : Answer → ℚ) :
    scan u (remember u) f (2^26) ∅ 26 = tries u * accepted u f :=
  conditional _ _ _ _ _ _
#print axioms same
#print axioms retries
end
end Short2755.Primary.RootGame.Alias29.External.Search

-- rss41004
