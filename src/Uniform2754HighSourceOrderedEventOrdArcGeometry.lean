import Uniform2754HighSourceOrderedEventOrdArcTransfer

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Arc
open Finset
noncomputable section
local notation "C" => ZMod 2049

def Covers (a : Model) (x : C) := ∀ i : ℕ, 95 ≤ i → i ≤ 1954 → x + ↑i ∈ a.mask

theorem one {a : Model} {x : C} (ha : Covers a x)
    {K R : Finset C} (hr : R.card = 2) (hk : K.card < 900)
    (hh : ∃ c ∈ K ∪ R, Far x c) : 1 ≤ (paid a K R).card := by
  obtain ⟨c,hc,i,hi,hi',rfl⟩ := hh
  have h := card_union_le K R
  obtain ⟨j,hj,hj',hm⟩ := Dense.arc_start (K ∪ R) x 95 i (by omega) (by omega) hc
  exact card_pos.mpr ⟨_,mem_inter.mpr ⟨hm,ha j hj (by omega)⟩⟩

theorem two {a : Model} {x : C} (ha : Covers a x)
    {S : Finset Site} {l : List ℕ} (hl : runsOf S = some l) (hr : l.length = 1)
    (hn : l.sum < 450) (hh : ∃ c ∈ (kids S).image cc, Far x c) (hne : S.Nonempty) :
    let K := (kids S).image cc
    Disjoint K (pair x) ∧ 2 ≤ (paid a K (pair x)).card := by
  intro K
  obtain ⟨hdis,h4⟩ := short_starts hl hr (by omega) hh hne
  refine ⟨hdis,?_⟩
  obtain ⟨b,hb⟩ := short_run hl hr
  obtain ⟨c,hc,i,hi,hi',he⟩ := hh
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hc
  obtain ⟨j,hj,ej⟩ := chain_kids_interval hb v hv
  have hs : Dense.starts (K ∪ pair x) ⊆ paid a K (pair x) ∪ ((pair x).image (fun y => y-1)) := by
    intro z hz
    have hz' := (mem_filter.mp hz).2.2
    rcases mem_union.mp hz' with hk|hp
    · refine mem_union_left _ (mem_inter.mpr ⟨hz,?_⟩)
      obtain ⟨w,hw,ew⟩ := mem_image.mp hk
      obtain ⟨k,hk,ek⟩ := chain_kids_interval hb w hw
      have hm := ha (i + 2*k - (2*j+1)) (by omega) (by omega)
      rw [Nat.cast_sub (by omega : 2*j+1 ≤ i+2*k)] at hm
      push_cast at hm
      convert hm using 1
      linear_combination -ew + ek - ej + he
    · exact mem_union_right _ (mem_image.mpr ⟨z+1,hp,add_sub_cancel_right _ _⟩)
  have h := (card_le_card hs).trans (card_union_le _ _)
  have hp : ((pair x).image (fun y => y-1)).card ≤ 2 :=
    card_image_le.trans ((card_insert_le _ _).trans (by simp))
  change 4 ≤ (Dense.starts (K ∪ pair x)).card at h4
  omega

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.Date.Arc
