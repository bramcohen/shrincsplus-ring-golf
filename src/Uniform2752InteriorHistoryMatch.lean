import Uniform2752InteriorHistoryReplay
import Uniform2752InteriorBandLabelStep
import Uniform2752InteriorHistoryTransport

open scoped Classical
set_option autoImplicit false

/-! A matched head has only one possible next label at a live prefix.
For an unmatched site a common exclusion set suffices. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
noncomputable section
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

/-! The rank and label of each stored excess determine the forced
part of the local budgets. Only unmatched extensions need pricing. -/
noncomputable section
open Finset
set_option maxHeartbeats 1200000
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ}

open Labels
namespace Histories
variable {Ω Λ : Type} [Fintype Λ] {I : Finset ρ} {b : ι → ℚ}
    (D : Histories M I Ω Λ)

theorem linked_of_last {c : ρ → Conf ι} {rank : ι → ℕ} (z : D.Ext c)
    (last : ∀ z : D.Ext c, ∀ y ∈ (D.src z.val.1).heads,
      rank ((D.src z.val.1).tail y) < rank y ∧
      D.label z.val.1 ((D.src z.val.1).tail y) = D.label z.val.1 y) :
    D.Linked c rank := by
  intro t _ y x he
  have atEach (u : D.Ext c) : rank x < rank y ∧ D.labs c u x = D.labs c u y := by
    have eq := congrArg (fun a : ρ → Conf ι => (a t).2 y) u.property.2.2
    have e : ((D.src u.val.1).config u.val.2 t).2 y = some x := eq.symm.trans he
    simp only [Plan.Sources.config] at e
    split at e
    · rename_i hy
      have tx := Option.some.inj e
      rw [← tx]
      exact last u y (u.property.2.1 hy.1)
    · contradiction
  exact ⟨(atEach z).1,fun u => (atEach u).2⟩

theorem bound (fallback : Λ) (h : M.Hyp H P) (b0 : ∀ y, 0 ≤ b y)
    (rank : (ρ → Conf ι) → ι → ℕ)
    (inj : ∀ c, M.ok I c → Set.InjOn (rank c) (M.U I c))
    (last : ∀ c, M.ok I c → ∀ z : D.Ext c, ∀ y ∈ (D.src z.val.1).heads,
      rank c ((D.src z.val.1).tail y) < rank c y ∧
      D.label z.val.1 ((D.src z.val.1).tail y) = D.label z.val.1 y)
    (nonhead : ∀ c, M.ok I c → ∀ y ∈ M.U I c, (∀ t ∈ I, (c t).2 y = none) →
      ∀ f, (∃ z : D.Ext c, Replay.agrees (M.U I c) (rank c) y f (D.labs c z)) →
      ∃ w, Replay.Budget (M.U I c) (rank c) (M.basic I b c) (D.labs c) (D.need c) y f w) :
    D.amount ≤ M.total I b := by
  have live : ∀ c, M.ok I c → Replay.Live (M.U I c) (rank c) (M.basic I b c)
      (D.labs c) (D.need c) := by
    intro c ok y hy f ext
    by_cases free : ∀ t ∈ I, (c t).2 y = none
    · exact nonhead c ok y hy free f ext
    obtain ⟨z,_⟩ := ext
    exact D.forced_at ok (D.linked_of_last z (last c ok)) y f free
  obtain ⟨a,ha⟩ := D.replay fallback h b0 rank inj live
  exact ha.trans (a.compare (Fintype.card_pos_iff.mpr ⟨fallback⟩) h)

#print axioms linked_of_last
#print axioms bound
end Histories
end

/-! Match the positive contact product, then eliminate the first
root. Dead sites require only a bound on their base. -/
noncomputable section
open Finset
set_option maxHeartbeats 1200000
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ}


open Labels
namespace Histories
variable {Ω Λ : Type} [Fintype Λ] {I : Finset ρ} {b : ι → ℚ}
    (D : Histories M I Ω Λ)

structure Prefix (b : ι → ℚ) where
  rank : (ρ → Conf ι) → ι → ℕ
  inj : ∀ c, M.ok I c → Set.InjOn (rank c) (M.U I c)
  last : ∀ c, M.ok I c → ∀ z : D.Ext c, ∀ y ∈ (D.src z.val.1).heads,
    rank c ((D.src z.val.1).tail y) < rank c y ∧
    D.label z.val.1 ((D.src z.val.1).tail y) = D.label z.val.1 y
  nonhead : ∀ c, M.ok I c → ∀ y ∈ M.U I c, (∀ t ∈ I, (c t).2 y = none) →
    ∀ f, (∃ z : D.Ext c, Replay.agrees (M.U I c) (rank c) y f (D.labs c z)) →
    ∃ w, Replay.Budget (M.U I c) (rank c) (M.basic I b c) (D.labs c) (D.need c) y f w

def mass (p : Ω → ι → ℚ) :=
  ∑ x ∈ D.W, (∏ t ∈ I, M.κ t ((D.plan x).terms t)) *
    ∏ y ∈ (D.plan x).present, p x y

theorem compare (fallback : Λ) (h : M.Hyp H P) (b0 : ∀ y, 0 ≤ b y)
    (prefixes : D.Prefix b) (p : Ω → ι → ℚ)
    (hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
      0 ≤ p x y ∧ p x y ≤ (D.src x).charge y + D.base x y) :
    D.mass p ≤ M.total I b := by
  refine le_trans ?_ (D.bound fallback h b0 prefixes.rank prefixes.inj prefixes.last prefixes.nonhead)
  exact sum_le_sum fun x hx => mul_le_mul_of_nonneg_left
    (prod_le_prod (fun y hy => (hit x hx y hy).1) (fun y hy => (hit x hx y hy).2))
    (prod_nonneg fun t _ => h.κ0 t _)

#print axioms compare
end Histories
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model

namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame
open Finset BandSites RootElim
noncomputable section
set_option maxHeartbeats 1200000

variable {ι Ω Λ : Type} [Fintype ι] [Fintype Λ] {f : Frame} {L : Layout ι}
    {A R : Finset Slot} {H : Slot → ℚ} {P b : ι → ℚ}
    {triple : Bool} {fee r : ℚ} {live : ι → Prop}

theorem matching (eq : f.t = L.first) (pay : f.Payment L R triple fee r)
    (h : L.model.Hyp H P) (left : ∀ t ∈ A, t < L.first) (right : ∀ t ∈ R, L.first < t)
    (b0 : ∀ y, 0 ≤ b y) (f0 : 0 ≤ fee)
    (dead : ∀ y, ¬live y → b y = 0 ∧ 0 ≤ P y)
    (budget : ∀ y, live y → b y + (∑ t ∈ A, L.model.Δ t y) +
      (if f.window (L.atSite y) then f.quote triple (L.atSite y) else 0) +
      (∑ t ∈ R, L.model.Δ t y) ≤ P y)
    (rank : ι → ℕ)
    (number : ∀ m ∈ L.model.Mon L.first, Set.BijOn rank m (range m.card))
    (cap : ∀ m ∈ L.model.Mon L.first, ∀ y ∈ m, live y →
      b y + (∑ t ∈ A, L.model.Δ t y) ≤ max (r - rank y) 0)
    (D : (L.model.prune live).Histories (A ∪ insert L.first R) Ω Λ)
    (fallback : Λ) (prefixes : D.Prefix b) (p : Ω → ι → ℚ)
    (hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
      0 ≤ p x y ∧ p x y ≤ (D.src x).charge y + D.base x y) :
    D.mass p ≤ (∏ t ∈ A, H t) *
      (fee * ((∏ t ∈ R, H t) * ∏ y ∈ L.model.Y, P y / 2048)) := by
  refine (D.compare fallback (h.prune live) b0 prefixes p hit).trans
    ((payment_cut eq pay live).sweep (h.prune live) left right b0 ?_ f0 ?_ number ?_)
  · intro y
    unfold Model.cutQuote
    split
    · exact quote_nonneg _ _ _
    · exact le_rfl
  · intro y
    by_cases hy : live y
    · simpa [Model.prune_delta,Model.cutQuote,hy] using budget y hy
    · simpa [Model.prune_delta,Model.cutQuote,hy,(dead y hy).1] using (dead y hy).2
  · intro m hm y hy
    by_cases ly : live y
    · simpa [Model.prune_delta,ly] using cap m hm y hy ly
    · simp only [Model.prune_delta,if_neg ly,sum_const_zero,(dead y ly).1,add_zero]
      exact le_max_right _ _

#print axioms matching
end

/-! Apply selection discounts and derive the first-marker falling cap
from a single directional site inequality on live sites. -/
noncomputable section
open Finset BandSites RootElim BandOrder
set_option maxHeartbeats 1200000

variable {ι Ω Λ : Type} [Fintype ι] [Fintype Λ] {f : Frame} {L : Layout ι}
    {A R : Finset Slot} {H H' : Slot → ℚ} {P Q b : ι → ℚ}
    {triple : Bool} {fee early late : ℚ} {live : ι → Prop} {a c e : ℕ}

theorem discounted (eq : f.t = L.first)
    (pay : f.Payment L R triple fee (firstPrice early late c e))
    (h : L.model.Hyp H P) (q0 : ∀ y, 0 ≤ Q y) (le : ∀ y, Q y ≤ P y)
    (drop : ∀ t, L.model.Discount H H' P Q t)
    (left : ∀ t ∈ A, t < L.first) (right : ∀ t ∈ R, L.first < t)
    (b0 : ∀ y, 0 ≤ b y) (f0 : 0 ≤ fee) (dead : ∀ y, ¬live y → b y = 0)
    (d : ι → ℕ) (price : ∀ y, P y - d y ≤ Q y)
    (budget : ∀ y, live y → b y + (∑ t ∈ A, L.model.Δ t y) +
      (if f.window (L.atSite y) then f.quote triple (L.atSite y) else 0) +
      (∑ t ∈ R, L.model.Δ t y) ≤ P y - d y)
    (rank : ι → ℕ)
    (number : ∀ m ∈ L.model.Mon L.first, Set.BijOn rank m (range m.card))
    (markers : ∀ m ∈ L.model.Mon L.first, ∀ y ∈ m, live y →
      P y ≤ (if (L.atSite y).role.date ≤ a+10 then early else late) ∧
      (if (L.atSite y).role.date ≤ a+10 then c else c-e) + rank y ≤ d y)
    (D : (L.model.prune live).Histories (A ∪ insert L.first R) Ω Λ)
    (fallback : Λ) (prefixes : D.Prefix b) (p : Ω → ι → ℚ)
    (hit : ∀ x ∈ D.W, ∀ y ∈ (D.plan x).present,
      0 ≤ p x y ∧ p x y ≤ (D.src x).charge y + D.base x y) :
    D.mass p ≤ (∏ t ∈ A, H' t) *
      (fee * ((∏ t ∈ R, H' t) * ∏ y ∈ L.model.Y, Q y / 2048)) := by
  refine matching eq pay (h.discount q0 le drop) left right b0 f0
    (fun y hy => ⟨dead y hy,q0 y⟩) (fun y hy => (budget y hy).trans (price y))
    rank number ?_ D fallback prefixes p hit
  intro m hm y hy alive
  obtain ⟨bound,deduction⟩ := markers m hm y hy alive
  have nn : 0 ≤ (if f.window (L.atSite y) then f.quote triple (L.atSite y) else 0) := by
    split
    · exact quote_nonneg _ _ _
    · exact le_rfl
  have rest : 0 ≤ ∑ t ∈ R, L.model.Δ t y :=
    sum_nonneg fun t _ => Model.Δ_nonneg h t y
  have paid := (le_add_of_nonneg_right nn).trans
    ((le_add_of_nonneg_right rest).trans (budget y alive))
  exact (paid.trans (sub_le_sub_left (Nat.cast_le.mpr deduction) _)).trans
    ((le_max_left _ _).trans (first_price bound))

#print axioms discounted
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Large.Direct.Frame
