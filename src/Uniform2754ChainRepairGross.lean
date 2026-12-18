import Uniform2754ChainRepairQuoted
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
namespace Visits
open _root_.Uniform2754.Transition (centeredMenu arrivalMenu byRuns byVisits many bucket
   uncovered started charge bucketHit StatePrice)
variable {A K U : Finset (Fin n)} {r : Fin n → Run} {i : Fin n} {f : StatePrice}

private theorem oneTop (fresh : Bool) (f : StatePrice) (C : ℚ) (s : ℕ) (M : Set4)
    (h : ∀ j≤ s+1,∀ S, f j S ≤ C) :
    byVisits fresh f s M ≤ (if fresh then 6 else 1)*C := by
  have e (j : ℕ) : _root_.Uniform2754.Transition.move f s M j ≤ C := by
    unfold _root_.Uniform2754.Transition.move
    split_ifs <;> exact h _ (by omega) _
  cases fresh <;> simp only [byVisits, Bool.false_eq_true, if_false, if_true] <;>
    linarith [e 0,e 1,e 2,e 3,e 4,e 5]

private theorem iterTop (fresh : Bool) (f : StatePrice) (C : ℚ) (s a : ℕ) (M : Set4)
    (h : ∀ j≤ s+a,∀ S, f j S ≤ C) :
    (byVisits fresh)^[a] f s M ≤ (if fresh then 6 else 1)^a*C := by
  induction a generalizing s M with
  | zero => simpa using h s (by omega) M
  | succ a ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact oneTop fresh _ _ _ _ fun j g S =>
      ih j S fun i t T => h i (by omega) T

theorem gross (j : Fin 11) (c N k d : ℕ) (P : Ask) (C : ℚ)
    (e : c≤k+d) (h : ∀ i≤k+d,∀ M,P N (k+d) i M ≤ C) :
    chart j c P N k d ≤ 6^d*C := by
  rw [chart,if_neg (by omega),byCount,many]
  have inner (j : ℕ) (g : j≤0+k) (M : Set4) :
      (byVisits true)^[d] (tolls P N k d) j M ≤ 6^d*C := by
    apply iterTop true
    intro i l S
    unfold tolls _root_.Uniform2754.Transition.charge
    apply Finset.sup'_le
    exact fun X _ => h i (by omega) X
  simpa using iterTop false ((byVisits true)^[d] (tolls P N k d)) (6^d*C) 0 k univ inner
#print axioms gross

end Visits
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

