import Uniform2754IncompleteWaveRun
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

theorem runFamilyLe (S : Spec) (hc : 0 < S.count) (hr : 0 < S.r)
    (K V : Finset (Fin n)) (dis : Disjoint K V)
    (good : Bool) (M I : ℕ) (hm : M < 16) (A : Finset X) (x : X → Fin n → Choice)
    (mem : ∀ a ∈ A, Terminal.legal K V false (x a) ∧ Terminal.supported (K ∪ V) (x a))
    (st : ∀ a ∈ A, maskState (K ∪ V) (x a) M ∧ (Terminal.liveSet (K ∪ V) (x a)).card = I)
    (flag : ∀ a ∈ A, good = true ↔ clearSlots V (x a) M)
    (g : X → ℚ) (L : ℚ) (pos : ∀ a ∈ A, 0 ≤ g a) (nn : 0 ≤ L)
    (rest : ∀ D ⊆ A, (∀ a ∈ D, ∀ d ∈ D, x a = x d) → ∑ a ∈ D, g a ≤ L) :
    ∑ a ∈ A, runPrice S K V (x a) * g a ≤
      ((V.card.factorial : ℚ) * (earlyTable S good M K.card V.card I : ℚ)) * L := by
  apply fiberProduct A x _ g _ L (fun _ _ => runNN ..) pos nn _ _ rest
  · exact fun _ _ _ _ eq => congrArg (runPrice S K V) eq
  intro D sub inj
  apply runPriceLe S hc hr K V dis good M I hm D x
    (fun a ha => (mem a (sub ha)).1) (fun a ha => st a (sub ha))
    (fun a ha => flag a (sub ha))
  intro a ha d hd eq
  apply inj ha hd
  funext i
  by_cases h : i ∈ K ∪ V
  · exact eq i h
  exact ((mem a (sub ha)).2 i h).trans ((mem d (sub hd)).2 i h).symm

#print axioms runFamilyLe
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
