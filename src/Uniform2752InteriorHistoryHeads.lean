import Uniform2752InteriorHistoryReplay
import Uniform2752InteriorBandLabelStep

/-! A matched head has only one possible next label at a live prefix.
For an unmatched site a common exclusion set suffices. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ}

open Labels
namespace Histories
variable {Ω Λ : Type} [Fintype Λ] {I : Finset ρ} {b : ι → ℚ}
    (D : Histories M I Ω Λ) {c : ρ → Conf ι} {rank : ι → ℕ}

theorem free_at (z : D.Ext c) (y : ι) :
    (∀ t ∈ I, (c t).2 y = none) ↔ y ∉ z.val.2 := by
  have eq := z.property.2.2
  exact Iff.trans (show (∀ t ∈ I, (c t).2 y = none) ↔
      (∀ t ∈ I, ((D.src z.val.1).config z.val.2 t).2 y = none) by
        exact iff_of_eq (congrArg (fun a : ρ → Conf ι => ∀ t ∈ I, (a t).2 y = none) eq))
    ((D.src z.val.1).free_iff z.property.2.1 y)

def Linked (c : ρ → Conf ι) (rank : ι → ℕ) :=
  ∀ t ∈ I, ∀ y x, (c t).2 y = some x →
    rank x < rank y ∧ ∀ z : D.Ext c, D.labs c z x = D.labs c z y

theorem forced_at (ok : M.ok I c) (link : D.Linked c rank)
    (y : ι) (f : ι → Λ) (used : ¬∀ t ∈ I, (c t).2 y = none) :
    ∃ w, Replay.Budget (M.U I c) rank (M.basic I b c) (D.labs c) (D.need c) y f w := by
  have one : M.basic I b c y = 1 := by simp [basic,used]
  have nonempty := used
  push Not at nonempty
  obtain ⟨t,ht,ne⟩ := nonempty
  obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp ne
  obtain ⟨lt,eq⟩ := link t ht y x hx
  have mem : x ∈ M.U I c := mem_union_right _ (mem_biUnion.mpr
    ⟨t,ht,((ok.1 t ht).2.1 y x hx).1⟩)
  refine Replay.forced (f x) one ?_ ?_
  · intro z agree
    exact (eq z).symm.trans (agree x mem lt).symm
  · intro z _
    have hit : y ∈ z.val.2 := by
      by_contra h
      exact used ((D.free_at z y).mpr h)
    simp [need,hit]

open Uniform2752InteriorBandRates

theorem nonhead_at {y : ι} {f : ι → Λ} (free : ∀ t ∈ I, (c t).2 y = none)
    {u q s owner point : ℕ} (hu : 2 ≤ u) (hq : 0 < q) (card : Fintype.card Λ = q)
    (live : 1024 < u * 2^s) (hw : owner < u) (hz : point < 2049)
    {A : ℚ} {d : ℕ} {E : Finset Λ} (enough : d ≤ E.card)
    (B : M.B = 2048) (bill : b y = max (value (Uniform2752InteriorBandRates.basic u q s) - d) 0 + A)
    (base exits : Λ → ℚ) (pos : ∀ l, 0 ≤ base l) (ep : ∀ l, 0 ≤ exits l)
    (cost : ∀ l, base l ≤ 1 ∨ base l ≤ Fresh.rate u owner s point)
    (forbidden : ∀ l ∈ E, base l = 0) (allow : ∑ l, exits l ≤ A)
    (hit : ∀ z : D.Ext c, Replay.agrees (M.U I c) rank y f (D.labs c z) →
      D.base z.val.1 y ≤ (base (D.labs c z y) + exits (D.labs c z y)) / 2048) :
    ∃ w, Replay.Budget (M.U I c) rank (M.basic I b c) (D.labs c) (D.need c) y f w := by
  refine ⟨fun l => (base l + exits l) / 2048,
    fun l => div_nonneg (add_nonneg (pos l) (ep l)) (by norm_num),?_,?_⟩
  · rw [Model.basic,if_pos free,B,bill]
    exact Fresh.live_step hu hq card live hw hz enough pos cost forbidden allow (fun _ => le_rfl)
  · intro z agree
    rw [need,if_neg ((D.free_at z y).mp free)]
    exact hit z agree

#print axioms free_at
#print axioms forced_at
#print axioms nonhead_at
end Histories
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
