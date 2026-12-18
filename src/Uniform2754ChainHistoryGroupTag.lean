import Uniform2754ChainHistoryGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
open Finset Contacts Paired.ChainHistory Paths
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 16000
variable {H : Type} [Fintype H] [DecidableEq H]

def selected (A W L : Finset H) : Kind → Finset H
  | .free => A
  | .older => W
  | .fresh => L
  | _ => ∅

def tag (s : H → Kind) (B : Kind → Finset H) (j : H) :=
  (s j, decide (j ∈ B (s j)))

theorem colored {s : H → Kind} {B : Kind → Finset H} (sub : ∀ c, B c ⊆ pool s c)
    (c : Kind) (d : Bool) :
    (univ.filter fun j => tag s B j = (c,d)) = if d then B c else pool s c \ B c := by
  ext j
  have iff : j ∈ B c → s j = c := fun h => (mem_filter.mp (sub c h)).2
  by_cases z : s j = c
  · cases d <;> simp [tag,z,pool]
  have h : j ∉ B c := fun h => z (iff h)
  cases d <;> simp [tag,z,pool,h]

theorem transport {s v : H → Kind} {B D : Kind → Finset H}
    (hs : ∀ c, B c ⊆ pool s c) (hv : ∀ c, D c ⊆ pool v c)
    (sizes : ∀ c, (pool s c).card = (pool v c).card)
    (sel : ∀ c, (B c).card = (D c).card) :
    ∃ e : Equiv.Perm H, s ∘ e = v ∧ ∀ c j, e j ∈ B c ↔ j ∈ D c := by
  have eq (y : Kind × Bool) :
      Fintype.card {j // tag v D j = y} = Fintype.card {j // tag s B j = y} := by
    obtain ⟨c,d⟩ := y
    rw [Fintype.card_subtype,Fintype.card_subtype,colored hv,colored hs]
    cases d <;> simp [card_sdiff_of_subset (hv c),card_sdiff_of_subset (hs c),sizes,sel]
  let E := fun y => Fintype.equivOfCardEq (eq y)
  let e := (Equiv.sigmaFiberEquiv (tag v D)).symm.trans
    ((Equiv.sigmaCongrRight E).trans (Equiv.sigmaFiberEquiv (tag s B)))
  have tg (j : H) : tag s B (e j) = tag v D j := (E _ ⟨j,rfl⟩).property
  have st (j) : s (e j) = v j := congrArg Prod.fst (tg j)
  refine ⟨e,funext st,?_⟩
  intro c j
  by_cases z : v j = c
  · have a := congrArg Prod.snd (tg j)
    simpa [tag,st,z] using a
  exact iff_of_false (fun h => z ((st j).symm.trans (mem_filter.mp (hs c h)).2))
    (fun h => z (mem_filter.mp (hv c h)).2)

theorem selectedSub {s : H → Kind} {A W L : Finset H} (a : A ⊆ pool s .free)
    (w : W ⊆ pool s .older) (l : L ⊆ pool s .fresh) :
    ∀ c, selected A W L c ⊆ pool s c := by
  intro c; cases c <;> simp [selected,a,w,l]
end
end Short2755.Primary.RootGame.Alias29.Reentry.ChainBins.Group
