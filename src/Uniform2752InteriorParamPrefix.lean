import Uniform2752InteriorHistoryLocal
import Uniform2752InteriorParamCredit

/-! A single live site is specified by its geometry and transition estimates.
The label budget and the last-record injection are consequences. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Histories
open Finset Labels Labels.Replay
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι ρ Ω Λ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ] [Fintype Λ]
    {M : Model ι ρ} {I : Finset ρ} {b : ι → ℚ} (D : M.Histories I Ω Λ)

structure RecordLocal (b : ι → ℚ) (c : ρ → Conf ι) (rank : ι → ℕ)
    (y : ι) (f : ι → Λ) where
  L : ℚ
  A : ℚ
  d : ℕ
  E : Finset Λ
  R : Finset ι
  a : ι → ℚ
  enough : d ≤ E.card
  live : (Fintype.card Λ : ℚ) ≤ L
  bill : max (L - d) 0 + A = b y
  pos : ∀ x ∈ R, 0 ≤ a x
  allow : ∑ x ∈ R, a x ≤ A
  avoid : ∀ z : D.Ext c, agrees (M.U I c) rank y f (D.labs c z) → D.labs c z y ∉ E
  transition : ∀ z : D.Ext c, agrees (M.U I c) rank y f (D.labs c z) →
    D.base z.val.1 y ≤ (L / Fintype.card Λ) / 2048 ∨
    ∃ x ∈ R, latest (M.U I c) rank y (D.labs c z) (D.labs c z y) = some x ∧
      D.base z.val.1 y ≤ (L / Fintype.card Λ + a x) / 2048

theorem recordBudget {c : ρ → Conf ι} {rank : ι → ℕ} {y : ι} {f : ι → Λ}
    (den : M.B = 2048) (free : ∀ t ∈ I, (c t).2 y = none)
    (l : D.RecordLocal b c rank y f) :
    ∃ w, Budget (M.U I c) rank (M.basic I b c) (D.labs c) (D.need c) y f w := by
  obtain ⟨nn,step⟩ := envelope_step (M.U I c) rank y f l.pos l.enough l.live l.allow
  refine ⟨_,nn,?_,?_⟩
  · rw [Model.basic,if_pos free,den,← l.bill]
    exact step
  intro z h
  rw [need,if_neg ((D.free_at z y).mp free),envelope,if_neg (l.avoid z h)]
  rcases l.transition z h with plain | ⟨x,hx,last,exit⟩
  · exact plain.trans (div_le_div_of_nonneg_right
      (le_add_of_nonneg_right (credit_nn _ l.pos _)) (by norm_num))
  · rw [← latest_agrees h] at last
    exact exit.trans (div_le_div_of_nonneg_right
      (add_le_add le_rfl (credit_ge _ l.pos hx last)) (by norm_num))

open Uniform2752InteriorBandRates

structure Seeded (b : ι → ℚ) (c : ρ → Conf ι) (rank : ι → ℕ)
    (y : ι) (f : ι → Λ) where
  u : ℕ
  s : ℕ
  owner : ℕ
  point : ℕ
  d : ℕ
  E : Finset Λ
  A : ℚ
  main : Λ → Option ι → Fresh.Exit
  separate : Λ → Option ι → Fresh.Exit
  width : 2 ≤ u
  count : 0 < Fintype.card Λ
  live : 1024 < u * 2^s
  hw : owner < u
  hz : point < 2049
  enough : d ≤ E.card
  bill : b y = max (value (Uniform2752InteriorBandRates.basic u (Fintype.card Λ) s) - d) 0 + A
  allow : ∑ l, (Fresh.surcharge s point (main l (latest (M.U I c) rank y f l)) +
      Fresh.surcharge s point (separate l (latest (M.U I c) rank y f l))) ≤ A
  hit : ∀ z : D.Ext c, agrees (M.U I c) rank y f (D.labs c z) →
      let l := D.labs c z y
      let r := latest (M.U I c) rank y (D.labs c z) l
      l ∉ E ∧ Fresh.Priced u owner s point (D.base z.val.1 y) (main l r) (separate l r)

abbrev Local (b : ι → ℚ) (c : ρ → Conf ι) (rank : ι → ℕ) (y : ι) (f : ι → Λ) :=
  D.RecordLocal b c rank y f ⊕ D.Seeded b c rank y f

theorem localBudget {c : ρ → Conf ι} {rank : ι → ℕ} {y : ι} {f : ι → Λ}
    (den : M.B = 2048) (free : ∀ t ∈ I, (c t).2 y = none)
    (l : D.Local b c rank y f) :
    ∃ w, Budget (M.U I c) rank (M.basic I b c) (D.labs c) (D.need c) y f w := by
  cases l with
  | inl a => exact D.recordBudget den free a
  | inr a =>
    exact D.local_budget free a.width a.count rfl a.live a.hw a.hz a.enough den
      a.bill a.main a.separate a.allow a.hit

structure Geometry (b : ι → ℚ) where
  den : M.B = 2048
  rank : (ρ → Conf ι) → ι → ℕ
  inj : ∀ c, M.ok I c → Set.InjOn (rank c) (M.U I c)
  last : ∀ c, M.ok I c → ∀ z : D.Ext c, ∀ y ∈ (D.src z.val.1).heads,
    latest (M.U I c) (rank c) y (D.labs c z) (D.labs c z y) =
      some ((D.src z.val.1).tail y)
  site : ∀ c, M.ok I c → ∀ y ∈ M.U I c, (∀ t ∈ I, (c t).2 y = none) →
    ∀ f, (∃ z : D.Ext c, agrees (M.U I c) (rank c) y f (D.labs c z)) →
      Nonempty (D.Local b c (rank c) y f)

def toPrefix (g : D.Geometry b) : D.Prefix b where
  rank := g.rank
  inj := g.inj
  last c ok z y hy := by
    have h := latest_spec (g.last c ok z y hy)
    exact ⟨h.2.1,h.2.2.1⟩
  nonhead c ok y hy free f live := by
    obtain ⟨l⟩ := g.site c ok y hy free f live
    exact D.localBudget g.den free l

#print axioms recordBudget
#print axioms localBudget
#print axioms toPrefix
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model.Histories
