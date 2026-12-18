import Uniform2754ChainDetailedCatalog
import Uniform2754ChainCompactFullBatch
namespace Uniform2754.ChainCompact.Full
open Uniform2754.Small
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
set_option exponentiation.threshold 200000

def routed (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (t l r : ℕ) :=
  (End.cells (s.k+(t+l)) (blob (Packed.shape u b) s.k r (t+l))).all fun o =>
    decide (Page.support p q (b+1) (Mix.next s t l o))

theorem loaded (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (t l r : ℕ)
    (e : routed blob p q u b s t l r = true) :
    ChainDetailed.loaded blob p q u b s t l r := by
  intro a c hac j _ nz
  let w := blob (Packed.shape u b) s.k r (t+l)
  let n := s.k+(t+l)
  have h : End.rawAt n w c a ≠ 0 := by
    change fieldAt 160 (End.rawAt n w c a) j ≠ 0 at nz
    intro h
    exact nz (by rw [h]; simp [fieldAt])
  have hm : (⟨c,a,End.rawAt n w c a⟩ : Mix.Outcome) ∈ End.cells n w :=
    (End.member _ _ _).mpr ⟨by dsimp [n]; omega,rfl,h⟩
  have hh := List.all_eq_true.mp e _ hm
  exact of_decide_eq_true hh

def supplyOne (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (t l : ℕ) :=
  let v := routed blob p q u b s t l
  if l ≤ s.h ∧ detailed q b s t l then
    if l=1 then v 1 && v 2 && v 5 && v 6 else
    (if t=1 ∧ l=0 ∧ q-Mix.count s=0 then true else v 0) &&
    (if t=1 ∧ l=0 ∧ 0<s.w then v 1 else true)
  else true

def supplied (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) :=
  (List.range 5).all fun t =>
    (List.range (5-t)).all fun l => supplyOne blob p q u b s t l

theorem available (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (h : supplied blob p q u b s = true) : ChainDetailed.Available blob p q u b s := by
  intro t _ l hl hd
  have e := hd.2.1
  have h₁ := List.all_eq_true.mp h t (List.mem_range.mpr (by omega))
  have h₂ := List.all_eq_true.mp h₁ l (List.mem_range.mpr (by omega))
  by_cases z : l=1
  · subst l
    simp only [supplyOne,hl,hd,and_self,if_true,Bool.and_eq_true] at h₂
    refine ⟨fun hz => (hz rfl).elim, ?_, fun _ h0 => (by omega)⟩
    intro _ r hr
    apply loaded
    rcases hr with rfl|rfl|rfl|rfl
    · exact h₂.1.1.1
    · exact h₂.1.1.2
    · exact h₂.1.2
    · exact h₂.2
  · simp only [supplyOne,hl,hd,and_self,if_true,z,if_false,Bool.and_eq_true] at h₂
    refine ⟨?_, fun hz => (z hz).elim, ?_⟩
    · intro _ hz
      apply loaded
      have ha := h₂.1
      rw [if_neg (by rintro ⟨rfl,rfl,hz'⟩; have := hz rfl rfl; omega)] at ha
      exact ha
    · intro ht h0 hw
      apply loaded
      have ha := h₂.2
      rw [if_pos ⟨ht,h0,hw⟩] at ha
      exact ha

#print axioms available
end Uniform2754.ChainCompact.Full
