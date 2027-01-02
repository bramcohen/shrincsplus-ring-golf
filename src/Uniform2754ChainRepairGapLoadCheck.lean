import Uniform2754ChainRepairGapLoadProfile
import Uniform2754ChainRepairGapLoadWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {w : Window}

def counts (x y : ℕ) (d : Bool) := if d then y else x

theorem countsLoad (p : Pick (Fin n)) :
    counts (load p false) (load p true) = load p := by funext d;cases d <;> rfl

def shortCell (u n : ℕ) (b : Fin 11) (c k : ℕ) (i : Bool)
    (V : ℕ → ℚ) (x y : ℕ) :=
  avg fun f : Bits 4 => ∑ d : Mask,Masks.ind (fits c d) *
    (avg fun a : Fin (radix b.val) => ∑ z : Masks.Mask,
      let m := needMask i d
      orientation (fixedMask c d) z * ((1 / discount m) *
        V (k+x+y) *
        tallyProduct u b.val n k (counts x y) m (stencil b.val f) c (fun r => stripAt b c r a z)))

def shortTable (u n : ℕ) (b : Fin 11) (c : ℕ) (i : Bool)
    (V : ℕ → ℚ) (s : Summary) :=
  packed u b.val n s (fun x y => max 0 (shortCell u n b c (s.pop 0) i V x y))

def longTable (u b n : ℕ) (w : Window) (i j : Bool) (F : Scalar) (s : Summary) :=
  packed u b n s (fun x y => max 0 (avg fun r => wholeRow u b n w i j F r (counts x y)))

theorem packedBound (hu : Width u) (hb : b < 11) (h : Limit4 b g)
    (A : ℕ → ℕ → ℚ) (X : Pick (Fin n) → ℚ)
    (e : ∀ p,X p = A (load p false) (load p true)) :
    (∑ p,weight g u b p * X p) ≤
      packed u b n (summary b g) (fun x y => max 0 (A x y)) := by
  refine le_trans ?_ (tabulate hu hb h _ (fun _ _ => le_max_left ..))
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_
    (prod_nonneg (fun _ _ => rateNonneg ..))
  rw [e]
  exact le_max_right ..

theorem longPaid (hu : Width u) (hb : b < 11) (h : Limit4 b g)
    (w : Window) (i j : Bool) (F : Scalar) :
    (∑ p,weight g u b p * avg (fun x => wholeRow u b n w i j F x (load p))) ≤
      longTable u b n w i j F (summary b g) := by
  unfold longTable
  refine packedBound hu hb h _ _ ?_
  intro p
  rw [countsLoad]

theorem shortPaid (hu : Width u) (b : Fin 11) (h : Limit4 b.val g)
    (c : ℕ) (i : Bool) (V : (Fin n → Status) → ℕ → ℚ) :
    avg (fun f => compressed b c u (stencil b.val f) V i g) ≤
      shortTable u n b c i (V g) (summary b.val g) := by
  unfold compressed shortTable
  have linear {A B : Type} [Fintype A] [Fintype B] (W : B → ℚ) (X : A → B → ℚ) :
      avg (fun a => ∑ r,W r*X a r) = ∑ r,W r * avg (fun a => X a r) := by
    unfold avg
    rw [sum_comm,sum_div]
    exact sum_congr rfl fun _ _ => by rw [←mul_sum,mul_div_assoc]
  rw [linear]
  refine packedBound hu b.isLt h _ _ ?_
  intro p
  rw [shortCell,countsLoad]
  rfl
end Single
end
noncomputable section
open Contacts Paths Finset Batch
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
namespace Single
variable {n u b : ℕ} {g : Fin n → Status} {w : Window}

structure PackedCheck (n u : ℕ) (b : Fin 11) (c : ℕ) (V : Summary → ℕ → ℚ)
    (Q : ℕ → Scalar) : Prop where
  last : ∀ i j w s,FitsSummary n w s → shortTable u n b c i (V s) s ≤ Q b.val i j w
  next : ∀ a,a < b.val → ∀ i j w s,FitsSummary n w s →
    longTable u a n w i j (Q (a+1)) s ≤ Q a i j w

theorem PackedCheck.toWord {b : Fin 11} {c : ℕ} {V : Summary → ℕ → ℚ} {Q : ℕ → Scalar}
    (h : PackedCheck n u b c V Q) (hu : Width u) :
    WordCheck (n:=n) u b c (fun g => V (summary b.val g)) Q := by
  constructor
  · intro i j g w t
    exact (shortPaid hu b t.reach c i _).trans (h.last i j w _ (FitsSummary.ofDesc t))
  intro a ha i j g w t
  exact (longPaid hu (ha.trans b.isLt) t.reach w i j _).trans
    (h.next a ha i j w _ (FitsSummary.ofDesc t))
end Single
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
