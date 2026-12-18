import Uniform2754ChainDetailedLoaded
import Uniform2754SmallBlob
import Uniform2754ChainBinsTransfer
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

open Group ChainActive

def marker (r : ℕ) := r=1 ∨ r=2 ∨ r=5 ∨ r=6

def Catalog (blob : Full.Blob) :=
  ∀ j < 6, ∀ k ≤ 8, ∀ m ≤ 4, k+m ≤ 8 → (j=0 → m=0) →
    Small.Digits.confirms (Spill.rowWidth j) (Spill.rowBlock j) k m 0 0 (blob j k 0 m) = true ∧
    (0 < m → 4 ≤ j → ∀ r, marker r →
      Small.Digits.confirms (Spill.rowWidth j) (Spill.rowBlock j) k (m-1) 1 r (blob j k r m) = true)

def Available (blob : Full.Blob) (p : S) (q u b : ℕ) (x : Mix.State) :=
  ∀ t ≤ q-Mix.count x+x.w, ∀ l ≤ x.h, Full.detailed q b x t l →
    (l≠1 → (t=1 → l=0 → 0<q-Mix.count x) → loaded blob p q u b x t l 0) ∧
    (l=1 → ∀ r, marker r → loaded blob p q u b x t l r) ∧
    (t=1 → l=0 → 0<x.w → loaded blob p q u b x t l 1)

theorem shapeRange {u b : ℕ} (hu : Width u) (hb : b<11) :
    Small.Packed.shape u b < 6 ∧ (Small.Packed.shape u b = 0 ↔ b=0) := by
  rcases hu with rfl|rfl|rfl <;> interval_cases b <;> decide +kernel

theorem ordinaryCheck {blob : Full.Blob} (cat : Catalog blob) {u b k m : ℕ}
    (hu : Width u) (hb : b < 11) (hm : m ≤ 4) (hk : k+m ≤ 8) (hz : b=0 → m=0) :
    Small.Digits.confirms u b k m 0 0 (blob (Small.Packed.shape u b) k 0 m) = true := by
  have h := shapeRange hu hb
  unfold Small.Digits.confirms
  rw [Spill.resultShape]
  exact (cat _ h.1 k (by omega) m hm hk (fun e => hz (h.2.mp e))).1

theorem markedCheck {blob : Full.Blob} (cat : Catalog blob) {u b k t r : ℕ}
    (hu : Width u) (hb : b < 11) (hm : t+1 ≤ 4) (hk : k+(t+1) ≤ 8) (hz : 2 ≤ b)
    (hr : marker r) :
    Small.Digits.confirms u b k t 1 r (blob (Small.Packed.shape u b) k r (t+1)) = true := by
  have h := shapeRange hu hb
  unfold Small.Digits.confirms
  rw [Spill.resultShape]
  have h4 : 4 ≤ Small.Packed.shape u b := by
    unfold Small.Packed.shape Small.Packed.skip
    split_ifs <;> omega
  exact (cat _ h.1 k (by omega) (t+1) hm hk (by omega)).2
    (by omega) (by omega) r hr

variable {s : H → Kind} {A W L : Finset H}
theorem natural (sa : A ⊆ pool s .free) (sw : W ⊆ pool s .older) (sl : L ⊆ pool s .fresh) :
    Spill.NaturalKinds (fun j : ↥(roster s A W L) => s j.val) := by
  intro j
  have e := j.property
  simp only [roster,mem_union] at e
  rcases e with ((h|h)|h)|h
  · exact Or.inl (mem_filter.mp h).2
  · exact Or.inr (Or.inl (mem_filter.mp (sa h)).2)
  · exact Or.inr (Or.inr (Or.inr (mem_filter.mp (sw h)).2))
  exact Or.inr (Or.inr (Or.inl (mem_filter.mp (sl h)).2))

theorem uniqueSlot (sa : A ⊆ pool s .free) (sw : W ⊆ pool s .older) (sl : L ⊆ pool s .fresh)
    (c : Kind) (hc : c=.older ∧ W.card=1 ∨ c=.fresh ∧ L.card=1) :
    ∃ x : ↥(roster s A W L), ChainActive.Unique (fun j => s j.val) x c := by
  let U := if c=.older then W else L
  have hU : U.card=1 := by unfold U;rcases hc with ⟨rfl,h⟩|⟨rfl,h⟩ <;> simp [h]
  obtain ⟨x,hx⟩ := card_eq_one.mp hU
  have ex : x ∈ U := by simp [hx]
  have sub : U ⊆ roster s A W L := by
    intro j hj
    simp only [roster,mem_union]
    unfold U at hj
    split at hj <;> tauto
  refine ⟨⟨x,sub ex⟩,fun j => ?_⟩
  change s j.val=c ↔ _
  rw [Subtype.ext_iff,show (⟨x,sub ex⟩ : ↥(roster s A W L)).val=x from rfl,←show j.val ∈ ({x} : Finset H) ↔ j.val=x from mem_singleton,←hx]
  have e := j.property
  simp only [roster,mem_union] at e
  unfold U
  rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩
  all_goals
    simp only [if_true,if_false,reduceCtorEq]
    constructor
    · intro h
      rcases e with ((a|a)|a)|a
      · have g := (mem_filter.mp a).2; simp [h] at g
      · have g := (mem_filter.mp (sa a)).2; simp [h] at g
      · first | exact a | have g := (mem_filter.mp (sw a)).2; simp [h] at g
      · first | exact a | have g := (mem_filter.mp (sl a)).2; simp [h] at g
    · intro a
      first | exact (mem_filter.mp (sw a)).2 | exact (mem_filter.mp (sl a)).2
#print axioms uniqueSlot
end
end Uniform2754.ChainDetailed
