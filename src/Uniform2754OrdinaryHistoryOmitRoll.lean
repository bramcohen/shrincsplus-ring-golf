import Uniform2754OrdinaryHistoryOmitExit
import Uniform2754OrdinaryHistoryOmitStep
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
open Contacts Paths Finset Partial.Flex.Wide.History2754
open Partial.Flex.Wide.History2754.Witness Partial.Flex.Wide.History2754.Witness.Discount
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 13000
variable {H : Type} [Fintype H] [DecidableEq H] {u : ℕ} {z : ℚ}

def keptRoll (u k : ℕ) (d : Fin 4) (C : RowCost H) : ℕ → Paired.Local H
  | 0 => fun i _ g => avg fun f => exitKept u k d C f i g
  | a+1 => fun i s g =>
    let c := 7-(a+1)
    avg fun f => keepFee u c k (stencil c f) defer (fun _ => keptRoll u k d C a) i s g

def surcharge (a k : ℕ) (z : ℚ) := 9^a * (48+(a:ℚ)*32) * err k z

theorem omitRoll (hu : Width u) (hq : Fintype.card H ≤ 28)
    (k : ℕ) (hz : 1 ≤ z) (d : Fin 4) (C : RowCost H)
    (a : ℕ) (ha : a ≤ 7) (i s : Bool) (g : H → Status) (h : domain (7-a) g) (un : unique g) :
    roll u 7 (Witness.maskedExit u d (costRows u (limitedRow C))) a i s g ≤
      keptRoll u k d C a i s g + surcharge a k z := by
  let Y := Witness.maskedExit u d (costRows u (limitedRow C))
  have exit (i v) (hv : domain (7:Fin 11).val v) : (avg fun f => Y f i v) ≤ 72 := by
    apply (avgMono (fun f => exitLimit hu hv hq d C f i)).trans
    rw [avgConst]
  induction a generalizing i s g with
  | zero =>
    rw [roll,keptRoll]
    apply (avgMono (fun f => omitExit hu h un hq k hz d C f i)).trans
    rw [avgPlus,avgConst]
    simp [surcharge]
  | succ a ih =>
    rw [roll,keptRoll]
    have e : 7-(a+1)+1=7-a := by omega
    have cap (i s v) (r : domain (7-(a+1)+1) v) :
        roll u 7 Y a i s v ≤ 9^a * 72 :=
      rollCap (b:=7) hu hq (by norm_num) exit a (show a ≤ 7 by omega) i s v (e ▸ r)
    have le (i s v) (r : domain (7-(a+1)+1) v) (t : unique v) :
        roll u 7 Y a i s v ≤ keptRoll u k d C a i s v + surcharge a k z :=
      ih (by omega) i s v (e ▸ r) t
    have p : 0 ≤ surcharge a k z := mul_nonneg (by positivity) (errPos hz)
    apply (avgMono (fun f => omitStep hu h un hq k hz f i s (by positivity) p cap le)).trans
    rw [avgPlus,avgConst]
    apply add_le_add le_rfl
    unfold surcharge
    rw [pow_succ,Nat.cast_succ]
    exact le_of_eq (by ring)

#print axioms omitRoll
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.History2754Arrival
