import Uniform2754HighSourceOrderedEventOrdPinFlow

/-! A paired set splits at any specified vertex into a connected run
and another paired set, with no bonds between them. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.RunCover
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 900000
variable {α : Type} [DecidableEq α]
variable (d : α → α)

def linked (S V : Finset α) : Prop :=
  ∀ x ∈ S, d x ∈ S → (x ∈ V ↔ d x ∈ V)

def whole (S : Finset α) : Prop :=
  ∀ V ⊆ S, linked d S V → V.Nonempty → V = S

def paired (S : Finset α) : Prop :=
  ∀ x ∈ S, d x ∈ S ∨ ∃ y ∈ S, d y = x

variable {d} {S V : Finset α}

theorem linked.diff (hl : linked d S V) : linked d S (S \ V) := by
  intro x hx hd
  simp only [mem_sdiff,hx,hd,hl x hx hd]

theorem linked.restrict (hl : linked d S V) (hs : paired d S) (hv : V ⊆ S) :
    paired d V := by
  intro x hx
  rcases hs x (hv hx) with hd | ⟨y,hy,rfl⟩
  · exact Or.inl ((hl x (hv hx) hd).mp hx)
  · exact Or.inr ⟨y,(hl y hy (hv hx)).mpr hx,rfl⟩

theorem linked.extend {W : Finset α} (hl : linked d S V) (hw : W ⊆ V)
    (h : linked d V W) : linked d S W := by
  intro x hx hd
  by_cases hv : x ∈ V
  · exact h x hv ((hl x hx hd).mp hv)
  · exact iff_of_false (fun e => hv (hw e)) (fun e => hv ((hl x hx hd).mpr (hw e)))

theorem find_run (d : α → α) {p : α} (hp : p ∈ S) :
    ∃ V ⊆ S, p ∈ V ∧ linked d S V ∧ whole d V := by
  let T := S.powerset.filter (fun V => p ∈ V ∧ linked d S V)
  have hS : S ∈ T := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hp,
    fun _ hx hd => iff_of_true hx hd⟩
  obtain ⟨V,hV,hmin⟩ := exists_min_image T card ⟨S,hS⟩
  obtain ⟨hsub,hpV,hL⟩ := mem_filter.mp hV
  have hs := mem_powerset.mp hsub
  have minimal {W : Finset α} (hw : W ⊆ V) (hpw : p ∈ W) (hl : linked d V W) : W = V :=
    eq_of_subset_of_card_le hw (hmin W (mem_filter.mpr
      ⟨mem_powerset.mpr (hw.trans hs),hpw,hL.extend hw hl⟩))
  refine ⟨V,hs,hpV,hL,?_⟩
  intro W hw hl hn
  by_cases hpw : p ∈ W
  · exact minimal hw hpw hl
  have e := minimal sdiff_subset (mem_sdiff.mpr ⟨hpV,hpw⟩) hl.diff
  obtain ⟨x,hx⟩ := hn
  have hm : x ∈ V \ W := e.symm ▸ hw hx
  exact ((mem_sdiff.mp hm).2 hx).elim

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.RunCover
