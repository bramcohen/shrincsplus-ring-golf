import Uniform2754ChainWarmProofTraceLagHornerRows
namespace WarmCore.Intake.Light.Lag.Horner
open Polynomial Uniform2754.Small.Packed
set_option maxHeartbeats 200000
set_option maxRecDepth 5000

def row (D : Rows) (t h : ℕ) := (D.getD t []).getD h 0

theorem first_mod (q L : ℕ) (rich : Bool) (y n t h : ℕ) (D : Deck) (ht : t+h≤L) :
    trim q L (t+h) (row (firstStage q L rich y n D) t h) =
      trim q L (t+h) (hsum q L rich y n t h radix D) := by
  unfold row
  induction D generalizing n h with
  | nil =>
    simp [firstStage,hsum,List.getD,List.getElem?_map,List.getElem?_range,show t<L+1 by omega,
      List.getElem?_replicate,show h<L+1-t by omega]
  | cons r D ih =>
    rw [firstStage,hsum,push_get _ _ _ _ _ _ _ (by rw [first_len];omega),Nat.zero_add,
        pushH_get _ _ _ _ _ _ _ _ _ (by rw [first_row_len _ _ _ _ _ _ _ (by omega)];omega),
        Nat.zero_add,trimEval]
    unfold hstep
    apply addEval
    · apply addEval
      · exact mulEval (ih _ _ ht) rfl
      · apply mulEval rfl
        split
        · rfl
        · exact weaken (ih _ _ (by omega)) (by omega)
    split
    · exact addEval (weaken (middle_mod _ _ _ _ _ _ (by omega)) (by omega))
        (mulEval (weaken (middle_mod _ _ _ _ _ _ (by omega)) (by omega)) rfl)
    split
    · exact mulEval rfl (weaken (middle_mod _ _ _ _ _ _ (by omega)) (by omega))
    · rfl

theorem table_read (q L : ℕ) (rich : Bool) (y n t h p b e : ℕ) (D : Deck) (Z : Rows)
    (hp : p≤q) (hb : b≤e) (he : e+(t+h)≤L)
    (fit : hsum q L rich y n t h 1 D < radix) (ok : firstStage q L rich y n D = Z) :
    limb radix (row Z t h) (address q L p b e) =
      (hsum q L rich y n t h (X : ℕ[X]) D).coeff (address q L p b e) := by
  apply readUpper hp hb he
  · rwa [hsum_eval]
  · rw [←ok,hsum_eval]
    exact first_mod _ _ _ _ _ _ _ _ (by omega)

#print axioms table_read

def fits (q L : ℕ) (rich : Bool) (y n : ℕ) (D : Deck) : Bool :=
  (List.range (L+1)).all fun t => (List.range (L+1-t)).all fun h =>
    decide (hsum q L rich y n t h 1 D < radix)

def Certifies (q L : ℕ) (rich : Bool) (y n : ℕ) (D : Deck) (Z : Rows) : Prop :=
  ∀ t h p b e, p ≤ q → b ≤ e → e+(t+h) ≤ L →
    limb radix (row Z t h) (address q L p b e) =
      (hsum q L rich y n t h (X : ℕ[X]) D).coeff (address q L p b e)

theorem certify {q L : ℕ} {rich : Bool} {y n : ℕ} {D : Deck} {Z : Rows}
    (fit : fits q L rich y n D = true) (ok : firstStage q L rich y n D = Z) :
    Certifies q L rich y n D Z := by
  simp only [fits,List.all_eq_true,List.mem_range,decide_eq_true_eq] at fit
  intro t h p b e hp hb he
  exact table_read q L rich y n t h p b e D Z hp hb he (fit t (by omega) h (by omega)) ok

#print axioms certify
