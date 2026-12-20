import Uniform2754IncompleteWaveZero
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
open _root_.Uniform2754.IncompleteRows (Roots)
open _root_.Uniform2754.IncompleteEndFold (wordKernel guardSeed billOf)
open _root_.Uniform2754.IncompleteSeedForm (virt)

def finish (p : Price) :=
  guardSeed (billOf _root_.Uniform2754.IncompleteRows.fee) (p 8)

def unpaidWords (p : Price) (k h : ℕ) :=
  wordKernel (block repairPrice p 0 false false)
    (wordKernel (block repairPrice p 4 true false) (finish p)) ⟨k,h,0⟩

def flat : Price := fun _ => (1,1)

/-- One shared collection of 435 rational comparisons. Each side uses
specified centers, h additional names and no marked names. -/
def SeedChecks : Prop := ∀ k h, k+h ≤ 28 → unpaidWords flat k h ≤ virt k h

theorem unpaidFlat (R : Roots) (k h : ℕ) :
    unpaidWords (rates R 0 0 0) k h = unpaidWords flat k h := by
  have eq (i : ℕ) : (rates R 0 0 0 i).1 = (flat i).1 := by
    simp [rates,flat,_root_.Uniform2754.IncompleteRows.price]
  unfold unpaidWords
  apply kernelZero eq
  intro i j
  apply kernelZero eq
  intro t u
  simp only [finish,guardSeed,_root_.Uniform2754.IncompleteEndFold.lin,eq,pow_zero]

theorem seedBound {R : Roots} (ok : Terminal.Rates R) (check : SeedChecks)
    (bs : List Bool) (C S : Finset (Fin n)) (small : n ≤ 28) (sep : Disjoint C S)
    {X : Type} (A : Finset X) (x y : X → Entry n)
    (one : ∀ t ∈ A, (x t).valid 36 bs 36 false C S ∅)
    (two : ∀ t ∈ A, (y t).valid 36 bs 40 false ((x t).next C) ((x t).remaining S) ∅)
    (inj : ∀ t ∈ A, ∀ z ∈ A, (x t).agrees (x z) → (y t).agrees (y z) → t = z) :
    let p := rates R 0 0 0
    ∑ t ∈ A, (x t).bill p 0 C ∅
      (lastBill p 4 (finish p) ((x t).next C) ((x t).remaining S) ∅ (y t)) ≤
      (S.card.factorial : ℚ) * (virt C.card S.card : ℚ) := by
  intro p
  have bound : C.card + S.card ≤ 28 := by
    rw [←card_union_of_disjoint sep]
    exact (show (C ∪ S).card ≤ n by simpa using card_le_univ (C ∪ S)).trans small
  have proof := chainBillFrom ok (by decide : 0 ≤ 8)
    (show Enough repairPrice from fun _ _ _ => le_rfl) bs false C S ∅ small sep
    (by simp) A x y (finish p) one two inj
  refine proof.trans ?_
  simp only [tailBill,endState,inter_empty,card_empty,Terminal.factor,Nat.factorial_zero,
    Nat.cast_one,one_mul,Nat.sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact NNRat.cast_le.mpr ((unpaidFlat R _ _).le.trans (check C.card S.card bound))

#print axioms seedBound
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
