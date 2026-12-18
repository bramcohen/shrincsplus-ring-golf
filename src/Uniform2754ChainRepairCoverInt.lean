import Uniform2754ChainRepairTake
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

namespace Integers
open Paths _root_.Alias29 _root_.Alias29.CDF

open Visits

def maxN (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => max (maxN f n) (f n)

theorem maxNge (f : ℕ → ℕ) (j n : ℕ) (h : j<n) : f j ≤ maxN f n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [maxN]
    by_cases e : j=n
    · subst j;exact le_max_right _ _
    exact le_max_of_le_left (ih (by omega))

theorem topId : masks.symm univ = ⟨15,by decide⟩ := by decide +kernel

def envelope (k : ℕ) (P : Page) (i m : ℕ) :=
  maxN (fun t => if subMask t m && (k==0 || t != 15) then P i t else 0) 16

theorem envelopeLe (k : ℕ) (P : Page) (i : ℕ) (M S : Set4)
    (w : Visits.covers none k M S) :
    P i (tag S) ≤ envelope k P i (tag M) := by
  unfold envelope
  have v : subMask (tag S) (tag M)=true := by
    unfold tag
    rw [subMaskOk,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
    exact w.1
  have z : (k==0 || tag S != 15) = true := by
    by_cases g : k=0
    · simp [g]
    have y : tag S≠15 := by
      intro h
      apply w.2 (by omega)
      apply masks.symm.injective
      rw [topId]
      exact Fin.ext h
    simp [y]
  refine le_trans ?_ (maxNge _ (tag S) 16 (masks.symm S).isLt)
  simp [v,z]

def direct (x : Source) (k : ℕ) (V : Page) : Page :=
  match x with
  | none => envelope k V
  | some _ => V

def totalPrice (x : Source) (k d D : ℕ) (V : Page) :=
  take x k d D (direct x k V)

theorem smallBound (j : Fin 11) (c N k d D : ℕ) (A : Page)
    (P : Ask) (v : gridOK (mode j c (k+d)) k d) (g : 0<D)
    (w : ∀ i≤k+d,∀ S,P N (k+d) i S ≤ norm (A i (tag S))/D) :
    chart j c P N k d ≤ norm (totalPrice (mode j c (k+d)) k d D A) := by
  refine takeBound j c N k d D _ P v g ?_
  intro i h M S e
  refine le_trans (w i h S) ?_
  cases t : mode j c (k+d) with
  | none =>
    rw [t] at e
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (envelopeLe k A i M S e)) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  | some r =>
    rw [t] at e
    have u : S=M := e
    subst S
    exact le_rfl
#print axioms smallBound

end Integers
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

