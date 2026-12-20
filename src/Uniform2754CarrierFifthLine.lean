import Uniform2754CarrierFifthCheck

/-! Split a large last-shift guard into independent reuse lines.
A line accepts precisely the tested displacements at that reuse count. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
open _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierPacked
noncomputable section
set_option exponentiation.threshold 1024
variable {n : ℕ}

def validLine (l : Label n) (rs : List Bundle) (depth : ℕ) (vs : List ℕ) (t : ℕ) :=
  every (fun d => decide (
    billed rs (n-1) l.part.i t d * t.factorial * 2^l.exponent * 2^245 ≤
      lookupGrid depth vs (l.part.N-t) d * l.part.scale * 33 *
        2^672 * ((n-1).factorial * 512^(n-1))))
    (n-(l.part.i+max l.lo t))

theorem of_lines {l : Label n} {rs : List Bundle} {depth : ℕ} {vs : List ℕ}
    (ok : (rs.all fun r => decide (r.a ≤ n-1)) = true)
    (lines : ∀ t ≤ l.hi, validLine l rs depth vs t = true) :
    validCharges l rs depth vs = true := by
  have all (m : ℕ) (hm : m ≤ l.hi+1) :
      every (validLine l rs depth vs) m = true := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change (every (validLine l rs depth vs) m && validLine l rs depth vs m) = true
      rw [ih (by omega),lines m (by omega)]
      rfl
  rw [validCharges,Bool.and_eq_true]
  exact ⟨ok,all _ le_rfl⟩

#print axioms of_lines
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
