import Uniform2754IncompleteTerminalPhysicalFit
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
namespace Ledger
variable {B : ℕ} {S U T : Finset (Fin n)} {bs : List Bool} {z : EndRow S}
    {c : Ledger n} {p : ℕ → ℚ≥0 × ℚ≥0}

def inGroup (c : Ledger n) (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool)
    (S U T F : Finset (Fin n)) (z : EndRow S) (e : Shape n) :=
  ∃ sub : T ∪ F ⊆ S, ∃ w ∈ group (T ∪ F) (isCenter T F),
    allBranches (T ∪ F) w (pullGuard sub z) ∧ c.Fits p B bs S U T w e

def covers (c : Ledger n) (p : ℕ → ℚ≥0 × ℚ≥0) (B : ℕ) (bs : List Bool)
    (S U : Finset (Fin n)) (m l : MaskRow S) (z : EndRow S) (e : Shape n) :=
  c.matchFirst B m ∧ c.matchLast l ∧
  ∃ d ∈ range (min c.survivors.card (4-(c.freshSet B S).card)+1),
    ∃ T ∈ c.survivors.powersetCard d, c.inGroup p B bs S U T (c.freshSet B S) z e

theorem turnNN (p : ℕ → ℚ≥0 × ℚ≥0) (U S : Finset (Fin n)) (e : Shape n) :
    0 ≤ turnCharge p U S e := by
  unfold turnCharge
  refine mul_nonneg (mul_nonneg (by positivity) (prod_nonneg fun _ _ => ?_))
    (prod_nonneg fun _ _ => ?_) <;> unfold unitFee <;> split <;> positivity

theorem groupLe (hi : B ≤ 44) (sub : U ⊆ S) (g : c.GuardOK B S)
    (st : T ⊆ c.survivors) (A : Finset (Shape n))
    (h : ∀ e ∈ A, c.inGroup p B bs S U T (c.freshSet B S) z e) :
    ∑ e ∈ A, turnCharge p U S e ≤
      (1 / 2^(44-B) : ℚ) * (c.staticFee p B U *
        drawGroup p B bs T (c.freshSet B S) (c.freshSet B S ∩ U) z) := by
  have inc : T ∪ c.freshSet B S ⊆ S :=
    (union_subset_union st (Subset.refl _)).trans g.inc
  rw [drawGroup,dif_pos inc,mul_sum,mul_sum]
  apply chargeCover A _ _ _ (fun e w => allBranches _ w (pullGuard inc z) ∧
    c.Fits p B bs S U T w e) (fun _ _ => turnNN ..)
  · intro e he
    obtain ⟨_,w,m,a,b⟩ := h e he
    exact ⟨w,m,a,b⟩
  intro w _ D _ hd
  by_cases ok : allBranches _ w (pullGuard inc z)
  · rw [Masks.ind,if_pos ok,mul_one]
    exact fitsCharge hi sub (g.sep.mono_left st) D (fun e he => (hd e he).2)
  have emp : D = ∅ := eq_empty_iff_forall_notMem.mpr fun e he => ok (hd e he).1
  rw [Masks.ind,if_neg ok,emp,sum_empty,mul_zero,mul_zero,mul_zero]

#print axioms groupLe
end Ledger
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
