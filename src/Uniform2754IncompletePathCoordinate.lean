import Alias29ContactsDrawAll
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.PathBill
open scoped Classical
noncomputable section
open Paths

theorem avgFirst {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [Nonempty C]
    (e : A ≃ B × C) (f : B → ℚ) :
    avg (fun a => f (e a).1) = avg f := by
  rw [avgCongr e,avgProd]
  simp only [Equiv.apply_symm_apply,avgConst]

theorem coordinate {ι : Type} [Fintype ι] [DecidableEq ι] (D : ι → Type)
    [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] (j : ι) (f : D j → ℚ) :
    avg (fun a : ∀ i, D i => f (a j)) = avg f :=
  avgFirst (Equiv.piSplitAt j D) f

theorem oneRank (i : Fin 11) (f : Fin (Paths.radix i.val) → ℚ) :
    avg (fun a : _root_.Alias29.Digest.Ranks => f ((splitRanks a).1 i)) = avg f := by
  have inst : ∀ j : Fin 11, Nonempty (Fin (Paths.radix j.val)) := by
    intro j
    exact ⟨⟨0,by unfold Paths.radix; split_ifs <;> decide⟩⟩
  exact (avgFirst splitRanks (fun a => f (a i))).trans
    (coordinate (fun j : Fin 11 => Fin (Paths.radix j.val)) i f)

#print axioms oneRank
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.PathBill
