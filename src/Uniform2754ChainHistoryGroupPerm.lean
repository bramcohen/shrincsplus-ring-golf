import Uniform2754ChainHistoryGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
open Finset Contacts Paired.ChainHistory Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]

def Symm (G : Table H) := ∀ (e : Equiv.Perm H) s, G (s ∘ e) = G s

theorem rowPerm (b i : ℕ) (e : Equiv.Perm H) (r : H → Run) (z : H → Fin (radix b)) (V : ℕ → ℚ) :
    row b (r ∘ e) (z ∘ e) i V = row b r z i V := by
  have ar : arrivals (r ∘ e) = arrivals r := by
    simp only [arrivals,card_filter]
    exact Equiv.sum_comp e (fun j => if (r j).toll=1 then 1 else (0:ℕ))
  have oc (j) : occupied (r ∘ e) j ↔ occupied r j := (e.surjective.exists (p:=fun x => ((r x).atSlot j).central = true)).symm
  have re : retained (r ∘ e) ↔ retained r := by
    simp only [retained,oc,Function.comp_apply]
    rw [←e.surjective.exists (p:=fun x => ((r x).atSlot 3).live = true)]
  have ou : Frame.outcome b (r ∘ e) (z ∘ e) = Frame.outcome b r z := by
    unfold Frame.outcome
    apply congrArg
    ext j
    simp only [_root_.Alias29.Transform.Dep.maximum,Function.comp_apply]
    refine le_antisymm (Finset.sup_le fun a _ => le_sup (f:=fun x => offerAt b ((r x).atom 2) (z x) j) (mem_univ (e a))) ?_
    apply Finset.sup_le
    intro a _
    obtain ⟨x,rfl⟩ := e.surjective a
    exact le_sup (f:=fun y => offerAt b ((r (e y)).atom 2) (z (e y)) j) (mem_univ x)
  simp only [row,ar,re,ou]

theorem weightPerm (b i : ℕ) (s : H → Kind) (G : Table H) (hs : Symm G)
    (r : H → Paired.Choice) (e : Equiv.Perm H) :
    weight b i (s ∘ e) G (r ∘ e) = weight b i s G r := by
  unfold weight
  congr 1
  let E := Equiv.arrowCongr e.symm (Equiv.refl (Fin (radix b)))
  refine Eq.trans (E.sum_comp _).symm ?_
  apply sum_congr rfl
  intro z _
  have sc := hs e (fun j => stepKind (s j) (r j))
  simp only [Function.comp_def] at sc ⊢
  rw [sc]
  exact rowPerm b i e (fun j => (r j).run) z _

end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
