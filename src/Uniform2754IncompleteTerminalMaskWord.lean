import Uniform2754IncompleteTerminalMaskPrice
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
open _root_.Uniform2754.IncompleteLaw (spec32)
open _root_.Uniform2754.IncompleteEndFold (tableOf)
variable {X : Type}

def runBill (p : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (K V U : Finset (Fin n)) (x : Fin n → Choice) :=
  maskPrice (K ∪ V) x * wordBits p U b K V x

theorem runBillNN (p : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (K V U : Finset (Fin n))
    (x : Fin n → Choice) : 0 ≤ runBill p b K V U x := by
  apply mul_nonneg _ (wordBitsNN ..)
  apply sum_nonneg
  intro j _
  exact mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity)

theorem runBillLe (p : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (paid : Bool)
    (K V U : Finset (Fin n)) (dis : Disjoint K V)
    (M I : ℕ) (A : Finset X) (x : X → Fin n → Choice)
    (mem : ∀ a ∈ A, legal K V paid (x a))
    (st : ∀ a ∈ A, maskState (K ∪ V) (x a) M ∧ (liveSet (K ∪ V) (x a)).card = I)
    (inj : ∀ a ∈ A, ∀ d ∈ A, (∀ i ∈ K ∪ V, x a i = x d i) → a = d) :
    ∑ a ∈ A, runBill p b K V U (x a) ≤ factor V.card (V ∩ U).card *
      (tableOf spec32 p b paid K.card V.card M I (V ∩ U).card : ℚ) := by
  have h := wordFeeLe spec32 p b paid K V U countPos ranksPos dis M I
    (A ×ˢ range spec32.count) Prod.snd (fun z => x z.1)
    (fun z hz => ⟨mem_range.mp (mem_product.mp hz).2,mem _ (mem_product.mp hz).1⟩)
    (fun z hz => st _ (mem_product.mp hz).1)
    (fun z hz w hw e a => Prod.ext (inj _ (mem_product.mp hz).1 _ (mem_product.mp hw).1 a) e)
  rw [sum_product] at h
  simpa only [comparisonEq spec32 _ p b K V U dis,runBill,maskPrice,sum_mul] using h

#print axioms runBillLe
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
