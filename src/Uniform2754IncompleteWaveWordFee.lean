import Uniform2754IncompleteWaveRecord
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

theorem wordFeeBound (S : Spec) (hc : 0 < S.count) (hr : 0 < S.r)
    (K V : Finset (Fin n)) (dis : Disjoint K V)
    (good : Bool) (M I : ℕ) (hm : M < 16) (A : Finset X) (j : X → ℕ) (x : X → Fin n → Choice)
    (mem : ∀ a ∈ A, j a < S.count ∧ Terminal.legal K V false (x a))
    (st : ∀ a ∈ A, maskState (K ∪ V) (x a) M ∧ (Terminal.liveSet (K ∪ V) (x a)).card = I)
    (flag : ∀ a ∈ A, good = true ↔ clearSlots V (x a) M)
    (inj : ∀ a ∈ A, ∀ d ∈ A, j a = j d → (∀ i ∈ K ∪ V, x a i = x d i) → a = d) :
    ∑ a ∈ A, (wordFee S (filterPrice every) 0 K V ∅ (j a) (x a) : ℚ) ≤
      (V.card.factorial : ℚ) * (earlyTable S good M K.card V.card I : ℚ) := by
  let f := fun a => (wordFee S (filterPrice every) 0 K V ∅ (j a) (x a) : ℚ)
  let c := fun a => code K V (j a) (x a)
  have bound : (V.card.factorial : ℚ) * ∑ a ∈ A, f a ≤
      Terminal.factor V.card (V ∩ ∅).card * ∑ z ∈ records S K.card V.card,
        partValue S good K.card V.card M I z := by
    apply multiplicity V ∅ A _ c f _ (fun _ _ => partNN ..)
    · intro a ha σ
      exact mem_sigma.mpr ⟨mem_range.mpr (mem a ha).1,
        wordMem S (filterPrice every) 0 _ (mem a ha).2⟩
    · intro a ha σ
      exact (partFee S dis (j a) σ (st a ha).1 (st a ha).2 good (flag a ha)).symm
    · intro a _ d _ σ τ h
      exact wordSame (congrArg (fun z : Record K.card V.card => z.2) h)
    intro a ha d hd σ h
    exact inj a ha d hd (congrArg Sigma.fst h)
      (wordRecover (congrArg (fun z : Record K.card V.card => z.2) h))
  rw [partSum S hc hr good _ _ _ _ hm,Terminal.factor,inter_empty,card_empty,
    Nat.factorial_zero,Nat.cast_one,one_mul,Nat.sub_zero] at bound
  exact le_of_mul_le_mul_left bound (by positivity)

#print axioms wordFeeBound
end EarlyCut
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
