import Uniform2754IncompleteWaveWordFee
import Uniform2754IncompleteTerminalRunFamily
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
namespace EarlyCut
open Terminal
open _root_.Uniform2754.IncompleteLaw (Spec)
variable {X : Type}

def runPrice (S : Spec) (K V : Finset (Fin n)) (x : Fin n → Choice) : ℚ :=
  (∑ j ∈ range S.count, comparisonPrice S j (K ∪ V) x) *
    wordBits (filterPrice every) ∅ 0 K V x

theorem runNN (S : Spec) (K V : Finset (Fin n)) (x : Fin n → Choice) :
    0 ≤ runPrice S K V x := by
  apply mul_nonneg _ (wordBitsNN ..)
  apply sum_nonneg
  intro j _
  exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)

theorem runPriceLe (S : Spec) (hc : 0 < S.count) (hr : 0 < S.r)
    (K V : Finset (Fin n)) (dis : Disjoint K V)
    (good : Bool) (M I : ℕ) (hm : M < 16) (A : Finset X) (x : X → Fin n → Choice)
    (mem : ∀ a ∈ A, Terminal.legal K V false (x a))
    (st : ∀ a ∈ A, maskState (K ∪ V) (x a) M ∧ (Terminal.liveSet (K ∪ V) (x a)).card = I)
    (flag : ∀ a ∈ A, good = true ↔ clearSlots V (x a) M)
    (inj : ∀ a ∈ A, ∀ d ∈ A, (∀ i ∈ K ∪ V, x a i = x d i) → a = d) :
    ∑ a ∈ A, runPrice S K V (x a) ≤
      (V.card.factorial : ℚ) * (earlyTable S good M K.card V.card I : ℚ) := by
  have h := wordFeeBound S hc hr K V dis good M I hm
    (A ×ˢ range S.count) Prod.snd (fun z => x z.1)
    (fun z hz => ⟨mem_range.mp (mem_product.mp hz).2,mem _ (mem_product.mp hz).1⟩)
    (fun z hz => st _ (mem_product.mp hz).1)
    (fun z hz => flag _ (mem_product.mp hz).1)
    (fun z hz w hw e a => Prod.ext (inj _ (mem_product.mp hz).1 _ (mem_product.mp hw).1 a) e)
  rw [sum_product] at h
  simpa only [comparisonEq S _ (filterPrice every) 0 K V ∅ dis,runPrice,sum_mul] using h

#print axioms runPriceLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
