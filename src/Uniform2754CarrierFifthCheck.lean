import Uniform2754CarrierFifthBin
import Uniform2754CarrierFifthLookup
import Uniform2754CarrierFifthIncoming

/-! Finite checks for the two interfaces of a labelled product.
The incoming check compares only entries in the output triangle. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
open _root_.Uniform2754.CarrierDerivative _root_.Uniform2754.CarrierPacked
noncomputable section
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 1024
variable {n : ℕ}

def validCharges (l : Label n) (rs : List Bundle) (depth : ℕ) (vs : List ℕ) :=
  (rs.all fun r => decide (r.a ≤ n-1)) &&
  every (fun t => every (fun d => decide (
    billed rs (n-1) l.part.i t d * t.factorial * 2^l.exponent * 2^245 ≤
      lookupGrid depth vs (l.part.N-t) d * l.part.scale * 33 *
        2^672 * ((n-1).factorial * 512^(n-1))))
    (n-(l.part.i+max l.lo t))) (l.hi+1)

theorem valid_charges {l : Label n} {rs : List Bundle} {depth : ℕ} {vs : List ℕ}
    (eq : l.part.V = grid depth vs) (ok : validCharges l rs depth vs = true) :
    (∀ r ∈ rs, r.a ≤ n-1) ∧
      ∀ t ≤ l.hi, ∀ d, l.part.i+max l.lo t+d < n → Fits l rs t d := by
  rw [validCharges,Bool.and_eq_true] at ok
  refine ⟨fun r hr => of_decide_eq_true (List.all_eq_true.mp ok.1 r hr),?_⟩
  intro t ht d hd
  rw [Fits,eq,grid_read]
  exact of_decide_eq_true (every_true _ (every_true _ ok.2 t (by omega)) d (by omega))

def validInput (l : Label n) (h : ℕ) (q : ℕ → ℕ) (depth : ℕ) (ps : List ℕ) :=
  every (fun t => decide (q t ≤ lookupGrid depth ps t h * 2^l.exponent)) (min h l.hi+1)

theorem valid_input {l : Label n} {h : ℕ} {q : ℕ → ℕ} {depth : ℕ} {ps : List ℕ}
    (eq : l.part.P = grid depth ps) (ok : validInput l h q depth ps = true) :
    ∀ t ≤ min h l.hi, q t ≤ (l.part.P.coeff t).coeff h * 2^l.exponent := by
  intro t ht
  rw [eq,grid_read]
  exact of_decide_eq_true (every_true _ ok t (by omega))

#print axioms valid_charges
#print axioms valid_input
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.Fifth
