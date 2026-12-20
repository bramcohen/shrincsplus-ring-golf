import Uniform2754IncompleteTerminalGuardCover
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
variable {B : ℕ} {S U : Finset (Fin n)} {bs : List Bool} {z : EndRow S}
    {c : Ledger n} {p : ℕ → ℚ≥0 × ℚ≥0} {m l : MaskRow S}

theorem coverLe (hi : B ≤ 44) (sub : U ⊆ S) (g : c.GuardOK B S)
    (A : Finset (Shape n)) (h : ∀ e ∈ A, c.covers p B bs S U m l z e) :
    ∑ e ∈ A, turnCharge p U S e ≤
      (1 / 2^(44-B) : ℚ) * c.charge p B bs S U m l z := by
  by_cases a : c.matchFirst B m
  · by_cases b : c.matchLast l
    · rw [charge,Masks.ind,if_pos a,one_mul,Masks.ind,if_pos b,one_mul,draw,
        drawTotal,mul_sum,mul_sum]
      apply chargeCover A _ _ _ (fun e d => ∃ T ∈ c.survivors.powersetCard d,
        c.inGroup p B bs S U T (c.freshSet B S) z e) (fun _ _ => turnNN ..)
        (fun e he => (h e he).2.2)
      intro d _ D _ hd
      rw [mul_sum,mul_sum]
      apply chargeCover D _ _ _ (fun e T => c.inGroup p B bs S U T (c.freshSet B S) z e)
        (fun _ _ => turnNN ..) hd
      intro T ht C _ hc
      exact groupLe hi sub g (mem_powersetCard.mp ht).1 C hc
    have emp : A = ∅ := eq_empty_iff_forall_notMem.mpr fun e he => b (h e he).2.1
    rw [emp,sum_empty,charge,Masks.ind,if_pos a,Masks.ind,if_neg b,zero_mul,mul_zero,mul_zero]
  have emp : A = ∅ := eq_empty_iff_forall_notMem.mpr fun e he => a (h e he).1
  rw [emp,sum_empty,charge,Masks.ind,if_neg a,zero_mul,mul_zero]

#print axioms coverLe
end Ledger
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
