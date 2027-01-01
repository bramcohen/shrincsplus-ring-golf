# The refusal tape behind the two physical clients

Implement the list change of SignerResourceTrade2752 at 90c049b9e
on 234c1c7cd. Move exhausted_eq_lost unchanged to RefusalTape2752
importing Alias29Refusal and Uniform2752CarryPath. Keep the theorem
in Alias29.Shortage.Keys.Family and import it back into OwnerStops.

```lean
theorem exhausted_eq_lost {S ι : Type} [Fintype ι] [DecidableEq ι]
    (v : Alias29.SignRetry.Visit S (BitVec 256)) (G A : BitVec 256 → Bool) (f : ι → BitVec 256)
    (hdec : ∀ n k s x, match v n k s x with
      | Alias29.SignRetry.Decision.issue => G x = true
      | Alias29.SignRetry.Decision.retry _ => G x = false ∧ A x = true
      | Alias29.SignRetry.Decision.skip _ => G x = false ∧ A x = false) :
    ∀ (n : ℕ) (L : List ι) (hL : L.length = n) (tape : Fin n → BitVec 256)
      (htape : ∀ i : Fin n, tape i = f (L.get (i.cast hL.symm))) (k : ℕ) (s : S),
      Alias29.SignRetry.exhausted v n k s tape = lost G A f L k
```

Induct on n with arbitrary state and retry budget. The empty list
and zero budget give true. On a cons with positive budget k+1,
the head equation is the tape hypothesis at zero. The tail hypothesis
at i follows by instantiating the original one at i.succ. An issue
gives false by the gate equation. A retry has false gate and true
offer, so apply induction at k with the returned state. A skip has
both tests false, so apply induction at k+1 with its own returned
state. No uniqueness premise is used in this induction.

For DirectRows.refusal the listSeries equation is reflexive.
Use the same unitPolicy.step_accept proof, deriving hit_offer by
case analysis on decode. A rejected offer cannot be a strict hit.
This supplies the decision premise. Keep the list embedding and
its original nodup premise in the application. Split the file at
the owner-specific opens. Use SignDirectTape2752 for these generic
results in SignLogRowLimits2752 and SignLogCapGate2752. Keep
SignDirectList2752 importing both the new path and OwnerStops for
owner_refusal, which really uses signer_hdec.

Count against the existing 4,096 B list reserve. No new credit for
the displaced imports. Recheck both original and redirected consumers.
