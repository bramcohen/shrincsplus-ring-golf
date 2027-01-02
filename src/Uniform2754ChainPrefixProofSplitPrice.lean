import Uniform2754ChainPrefixProofIdle
import Uniform2754ChainPrefixProofCanonical
import Uniform2754ChainRepairGapClipGrow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


variable {N : ℕ}

def factors (N : ℕ) (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ)
    (X : ℚ) :=
  ∑ d : Mask, Masks.ind (fits c d) * profile b c u k d (needMask i d) X p

def finitePrice (N : ℕ) (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ)
    (v : Fin (N+1) → ℚ) :=
  ∀ t : Fin (N+1), factors N b c u k i p t.val =
    ∑ s, v s * (t.val:ℚ)^s.val

theorem readPrice (y : ℕ → ℕ → ℚ) (b : Fin 11) (c u k : ℕ) (i : Bool)
    (p : Bool → ℕ) (v : Fin (N+1) → ℚ) (h : finitePrice N b c u k i p v)
    (ha : k+p false+p true ≤ N) :
    scan (canonical N (fun _ => y)) b c u k i p =
    ∑ s, v s * y (k+p false+p true) s.val := by
  let E := canonical N (fun _ => y)
  let a := k+p false+p true
  have e (d : Mask) (t : Fin (N+1)) :
      E.factor (needMask i d) t a = E.factor ∅ t a := rfl
  change scan E b c u k i p = _
  unfold scan
  simp only [← show a = k+p false+p true from rfl,e,mul_sum]
  rw [sum_comm]
  have step (t : Fin (N+1)) :
      (∑ d : Mask, Masks.ind (fits c d) *
        (E.factor ∅ t a * profile b c u k d (needMask i d) (E.base t) p)) =
        ∑ s, v s * (E.factor ∅ t a * E.base t ^ s.val) := by
    simp_rw [mul_left_comm (Masks.ind _) (E.factor ∅ t a)]
    rw [←mul_sum]
    change E.factor ∅ t a * factors N b c u k i p t.val = _
    rw [h t,mul_sum]
    exact sum_congr rfl fun s _ => mul_left_comm _ _ _
  simp_rw [step]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [←mul_sum,←E.exactAt ∅ a s.val ha (by omega)]

end Mixed.Ending
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
variable {n : ℕ}


namespace Mixed.Ending
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
variable {u c : ℕ} {b : Fin 11} {g : Fin n → Status}
    {f : Bits 4} {w : Window}




variable {Y : Pay}


variable {N : ℕ}


def byFlag (i : Bool) (d : Mask) : Bool := decide (needMask i d ≠ ∅)

def splitFactors (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ)
    (flag : Bool) (X : ℚ) :=
  ∑ d : Mask, if byFlag i d = flag then
    Masks.ind (fits c d) * profile b c u k d (needMask i d) X p else 0

def splitSeries (N : ℕ) (b : Fin 11) (c u k : ℕ) (i : Bool) (p : Bool → ℕ)
    (v : Bool → Fin (N+1) → ℚ) :=
  ∀ flag (t : Fin (N+1)), splitFactors b c u k i p flag t.val =
    ∑ s, v flag s * (t.val:ℚ)^s.val

def flagged (y : Bool → ℕ → ℕ → ℚ) : Pay := fun m => y (decide (m ≠ ∅))

theorem splitPrice (y : Bool → ℕ → ℕ → ℚ) (b : Fin 11) (c u k : ℕ) (i : Bool)
    (p : Bool → ℕ) (v : Bool → Fin (N+1) → ℚ) (h : splitSeries N b c u k i p v)
    (ha : k+p false+p true ≤ N) :
    scan (canonical N (flagged y)) b c u k i p =
    ∑ flag, ∑ s, v flag s * y flag (k+p false+p true) s.val := by
  let E := canonical N (flagged y)
  let a := k+p false+p true
  let rep (q : Bool) : Mask := if q then {0} else ∅
  have ok (q : Bool) : decide (rep q ≠ ∅) = q := by cases q <;> simp [rep]
  have e (d : Mask) (t : Fin (N+1)) (q : Bool) (he : byFlag i d = q) :
      E.factor (needMask i d) t a = E.factor (rep q) t a := by
    unfold byFlag at he
    simp only [E,canonical,flagged,ok,he]
  change scan E b c u k i p = _
  unfold scan
  rw [← sum_fiberwise univ (byFlag i)]
  apply sum_congr rfl
  intro flag _
  rw [sum_filter]
  simp only [mul_sum,ite_sum_zero]
  rw [sum_comm]
  have step (t : Fin (N+1)) :
      (∑ d : Mask, if byFlag i d = flag then Masks.ind (fits c d) *
        (E.factor (needMask i d) t a * profile b c u k d (needMask i d) (E.base t) p) else 0) =
        ∑ s, v flag s * (E.factor (rep flag) t a * E.base t ^ s.val) := by
    trans E.factor (rep flag) t a * splitFactors b c u k i p flag t.val
    · rw [splitFactors,mul_sum]
      apply sum_congr rfl
      intro d _
      split
      · rename_i he
        rw [e d t flag he,mul_left_comm]
        <;> rfl
      · rw [mul_zero]
    rw [h flag t,mul_sum]
    exact sum_congr rfl fun s _ => mul_left_comm _ _ _
  refine (sum_congr rfl (fun t _ => step t)).trans ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [←mul_sum,←E.exactAt (rep flag) a s.val ha (by omega),flagged,ok]

end Mixed.Ending
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix
