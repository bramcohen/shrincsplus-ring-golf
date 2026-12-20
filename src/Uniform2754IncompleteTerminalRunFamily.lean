import Uniform2754IncompleteTerminalRowFamily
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

def supported (S : Finset (Fin n)) (x : Fin n → Choice) :=
  ∀ i ∉ S, x i = (.dark,0)

theorem runFamily (p : ℕ → ℚ≥0 × ℚ≥0) (b : ℕ) (paid : Bool)
    (K V U : Finset (Fin n)) (dis : Disjoint K V)
    (M I : ℕ) (A : Finset X) (x : X → Fin n → Choice)
    (mem : ∀ a ∈ A, legal K V paid (x a) ∧ supported (K ∪ V) (x a))
    (st : ∀ a ∈ A, maskState (K ∪ V) (x a) M ∧ (liveSet (K ∪ V) (x a)).card = I)
    (g : X → ℚ) (L : ℚ) (pos : ∀ a ∈ A, 0 ≤ g a) (nn : 0 ≤ L)
    (rest : ∀ D ⊆ A, (∀ a ∈ D, ∀ d ∈ D, x a = x d) → ∑ a ∈ D, g a ≤ L) :
    ∑ a ∈ A, runBill p b K V U (x a) * g a ≤
      (factor V.card (V ∩ U).card *
        (tableOf spec32 p b paid K.card V.card M I (V ∩ U).card : ℚ)) * L := by
  apply fiberProduct A x _ g _ L (fun _ _ => runBillNN ..) pos nn _ _ rest
  · exact fun _ _ _ _ eq => congrArg (runBill p b K V U) eq
  intro D sub inj
  apply runBillLe p b paid K V U dis M I D x
    (fun a ha => (mem a (sub ha)).1) (fun a ha => st a (sub ha))
  intro a ha d hd eq
  apply inj ha hd
  funext i
  by_cases h : i ∈ K ∪ V
  · exact eq i h
  exact ((mem a (sub ha)).2 i h).trans ((mem d (sub hd)).2 i h).symm

#print axioms runFamily
end Terminal
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
