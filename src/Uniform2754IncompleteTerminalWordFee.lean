import Uniform2754IncompleteTerminalWordState
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 550000
set_option maxRecDepth 2700
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
namespace AnyCut
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
namespace Terminal
open _root_.Uniform2754.IncompleteLaw (Spec)
open _root_.Uniform2754.IncompleteEndFold (tableOf)
variable (S : Spec) (p : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (paid : Bool) (K V u : Finset (Fin n))

def wordFee (j : ℕ) (x : Fin n → Choice) :=
  S.fee j * (∏ i ∈ K ∪ V, S.comp j (x i).2 * 2⁻¹ ^ spent (x i).1) *
    ∏ i ∈ V, if i ∈ u then (p (lagAt b (x i).1)).2 else (p (lagAt b (x i).1)).1

theorem recordedFee (dis : Disjoint K V) (j : ℕ) (x : Fin n → Choice) (σ : LabelOrder V) :
    (recorded S p b paid K V u j x σ).weight = wordFee S p b K V u j x := by
  rw [(afterRead S p b paid K V u j x σ).weight,(beforeRead S K j x).weight]
  simp only [contribution,old,arrivals,outcomes,one_mul,decide_eq_true_eq,
    wordFee,prod_union dis,prod_mul_distrib]
  ac_rfl

theorem maskUnique {s : Finset (Fin n)} {x : Fin n → Choice} {M N : ℕ}
    (h : maskState s x M) (a : maskState s x N) : M = N := by
  apply Nat.eq_of_testBit_eq
  exact fun l => Bool.eq_iff_iff.mpr ((h l).trans (a l).symm)

theorem wordFeeLe {X : Type} (hc : 0 < S.count) (hr : 0 < S.r) (dis : Disjoint K V)
    (M I : ℕ) (A : Finset X) (j : X → ℕ) (x : X → Fin n → Choice)
    (mem : ∀ a ∈ A, j a < S.count ∧ legal K V paid (x a))
    (st : ∀ a ∈ A, maskState (K ∪ V) (x a) M ∧ (liveSet (K ∪ V) (x a)).card = I)
    (inj : ∀ a ∈ A, ∀ d ∈ A, j a = j d → (∀ i ∈ K ∪ V, x a i = x d i) → a = d) :
    ∑ a ∈ A, (wordFee S p b K V u (j a) (x a) : ℚ) ≤
      factor V.card (V ∩ u).card * (tableOf S p b paid K.card V.card M I (V ∩ u).card : ℚ) := by
  apply wordMass S hc hr p b paid K V u M I A j x _ mem inj
  intro a ha σ
  change _ = ((recorded S p b paid K V u (j a) (x a) σ).atState M I (V ∩ u).card : ℚ)
  rw [Trace.atState,if_pos,recordedFee S p b paid K V u dis]
  exact ⟨maskUnique (wordMask S p b paid K V u (j a) (x a) σ) (st a ha).1,
    (wordLive S p b paid K V u _ _ _ dis).trans (st a ha).2,wordMarks ..⟩

#print axioms wordFeeLe
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
