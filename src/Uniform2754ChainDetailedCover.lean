import Uniform2754ChainDetailedWaive
import Uniform2754ChainDetailedRoles
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

open Group
variable {blob : Full.Blob} {p : S} {q u b : ℕ} {s : H → Kind}

theorem activeBound (cat : Catalog blob) (hu : Width u) (hb : b < 11)
    (hs : valid b s) (hc : ChainCompact.Page.support p q b (state s))
    (av : Available blob p q u b (state s))
    (A W L : Finset H) (sa : A ⊆ pool s .free) (sw : W ⊆ pool s .older)
    (sl : L ⊆ pool s .fresh) (eq : Fintype.card H=q)
    (a w l : ℕ) (ea : A.card=a) (ew : W.card=w) (el : L.card=l)
    (hd : Full.detailed q b (state s) (a+w) l) (i : ℕ) (d : Fin 4) :
    activeRow u b s (roster s A W L) (a+w) l (spikeW a w l) d (nextTable p q u (b+1)) i ≤
      ChainDetailed.route blob p q u b (state s) i (a+w) l (spikeW a w l) := by
  have hm : (roster s A W L).card = population s .center + (a+w+l) := by
    rw [rosterCard sa sw sl];omega
  have hk := ChainActive.allCenters s (roster s A W L) (fun _ h =>
    mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
  have fa : a ≤ q-Mix.count (state s) := by rw [←eq,←free,←ea];exact card_le_card sa
  have fw : w ≤ (state s).w := by rw [←ew];exact card_le_card sw
  have fl : l ≤ (state s).h := by rw [←el];exact card_le_card sl
  have ks := natural sa sw sl
  refine (promote p q u b s _ (a+w) l _ d i hk hm).trans ?_
  obtain ⟨ord,hot,warm⟩ := av (a+w) (by omega) l fl hd
  by_cases ewarm : spikeW a w l = true
  · rw [ewarm]
    simp [spikeW] at ewarm
    obtain ⟨rfl,rfl,rfl⟩ := ewarm
    obtain ⟨x,hx⟩ := uniqueSlot sa sw sl .older (Or.inl ⟨rfl,ew⟩)
    have hz := hs.2.2 x.val ((hx x).mpr rfl)
    exact (warmResult hu hb cat hk ks hm hd (by omega) hx (warm rfl rfl fw) i d).le
  rw [Bool.eq_false_iff.mpr ewarm]
  by_cases e : l=1
  · subst e
    obtain ⟨x,hx⟩ := uniqueSlot sa sw sl .fresh (Or.inr ⟨rfl,el⟩)
    exact hotResult hu hb cat hk ks hm hd (hs.2.1 x.val ((hx x).mpr rfl)) hx (hot rfl) i d
  have hz (h : b=0) : a+w+l=0 := by
    have q1 := hc.2.2.2.1 (show b≤1 by omega)
    have q2 := hd.2.2.2
    omega
  have eload := ord e (by
    intro h z
    by_contra! fail
    apply ewarm
    simp only [spikeW,decide_eq_true_eq]
    omega)
  exact (plainResult hu hb cat hk ks hm hd hz e eload i d).le

theorem cover (cat : Catalog blob) (hu : Width u) (hb : b < 11)
    (hs : valid b s) (hc : ChainCompact.Page.support p q b (state s))
    (av : Available blob p q u b (state s))
    (eq : Fintype.card H=q) (hq : 1 ≤ q) (cap : q ≤ 28) (i : ℕ) :
    Group.Cover u b s (book u (ChainCompact.Page.support p q) (ChainCompact.Page.price p q) (b+1)) i
      (ChainDetailed.route blob p q u b (state s) i) := by
  rw [bookEq p q u _ eq]
  intro a ha w hw l hl
  obtain ⟨A,sa,ea⟩ := exists_subset_card_eq ha
  obtain ⟨W,sw,ew⟩ := exists_subset_card_eq hw
  obtain ⟨L,sl,el⟩ := exists_subset_card_eq hl
  refine ⟨s,A,W,L,fun _ => rfl,sa,sw,sl,ea,ew,el,?_⟩
  intro d
  subst a w l
  by_cases hd : Full.detailed q b (state s) (A.card+W.card) L.card
  · rw [countedRow u b s d _ i sa sw sl]
    exact activeBound cat hu hb hs hc av A W L sa sw sl eq _ _ _ rfl rfl rfl hd i d
  exact fallbackPrice blob p s i d A W L sa sw sl eq hu hb hq cap hs hc.2.1 hd
#print axioms cover
end
end Uniform2754.ChainDetailed
