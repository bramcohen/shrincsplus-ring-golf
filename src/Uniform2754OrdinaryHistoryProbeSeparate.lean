import Uniform2754OrdinaryHistoryProbeEnvelope
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Compare
variable {A B S T : Type} {M : Machine A B S} {L : Machine A B T}
variable (R : Ratio M L) (U : Ratio L M)

def represents (n : ℕ) (limit : ℚ) (s : S) (t : T) :=
  R.live n s t ∧ U.live n t s ∧ R.bound n s t * U.bound n t s ≤ limit

def read (K : Machine A B S) (s : S) {n : ℕ} (z : Trace A B n) :=
  K.price s (List.ofFn z.1) z.2

variable {n : ℕ} {limit : ℚ} {s s' : S} {t : T}
theorem cross (h : represents R U n limit s t) (u : represents R U n limit s' t)
    (x : Trace A B n) :
    read M s x ≤ (R.bound n s t * U.bound n t s') * read M s' x := by
  have a : read M s x ≤ R.bound n s t * read L t x := by
    simpa only [read,List.length_ofFn] using R.sound (List.ofFn x.1) x.2 s t
      (by simpa only [List.length_ofFn] using h.1)
  have b : read L t x ≤ U.bound n t s' * read M s' x := by
    simpa only [read,List.length_ofFn] using U.sound (List.ofFn x.1) x.2 t s'
      (by simpa only [List.length_ofFn] using u.2.1)
  rw [mul_assoc]
  exact a.trans (mul_le_mul_of_nonneg_left b (R.pos _ _ _ h.1))

theorem separation (h : represents R U n limit s t) (u : represents R U n limit s' t)
    (x y : Trace A B n) :
    read M s x * read M s' y ≤ limit^2 * (read M s' x * read M s y) := by
  have g (a : S) (z : Trace A B n) : 0 ≤ read M a z := M.positive _ _ _
  have e := cross R U h u x
  have f := cross R U u h y
  refine (mul_le_mul e f (g _ _) ((g _ _).trans e)).trans ?_
  rw [mul_mul_mul_comm]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg (g _ _) (g _ _))
  have r := mul_nonneg (R.pos _ _ _ h.1) (U.pos _ _ _ h.2.1)
  have l := mul_nonneg (R.pos _ _ _ u.1) (U.pos _ _ _ u.2.1)
  rw [sq]
  refine le_trans ?_ (mul_le_mul h.2.2 u.2.2 l (r.trans h.2.2))
  exact le_of_eq (by ring)

#print axioms separation
end Compare
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
