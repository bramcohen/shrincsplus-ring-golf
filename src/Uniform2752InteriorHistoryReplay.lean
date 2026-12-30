import Uniform2752InteriorHistoryPrefix
import Uniform2752InteriorBandRankAmount

/-! The prefix budget is needed simultaneously only for histories
with the same matching configuration and the same earlier labels. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
variable {ι ρ : Type} [Fintype ι] [Fintype ρ] [LinearOrder ρ]
    {M : Model ι ρ} {H : ρ → ℚ} {P : ι → ℚ} {v : ρ}

open Labels
variable {Ω Λ : Type} [Fintype Λ] {I : Finset ρ} {b : ι → ℚ}

structure Histories (M : Model ι ρ) (I : Finset ρ) (Ω Λ : Type) where
  W : Finset Ω
  plan : Ω → M.Plan I
  src : ∀ x, (plan x).Sources
  base : Ω → ι → ℚ
  pos : ∀ x ∈ W, ∀ y, 0 ≤ base x y
  label : Ω → ι → Λ
  unique : ∀ x ∈ W, ∀ y ∈ W, (plan x).terms = (plan y).terms →
    (∀ j ∈ (plan x).present, label x j = label y j) → x = y

namespace Histories
variable (D : Histories M I Ω Λ)

def Ext (c : ρ → Conf ι) :=
  { z : Ω × Finset ι // z.1 ∈ D.W ∧ z.2 ⊆ (D.src z.1).heads ∧ c = (D.src z.1).config z.2 }

def labs (c : ρ → Conf ι) (z : D.Ext c) := D.label z.val.1

def need (c : ρ → Conf ι) (z : D.Ext c) (y : ι) : ℚ :=
  if y ∈ z.val.2 then 1 else D.base z.val.1 y

def amount :=
  ∑ x ∈ D.W, (∏ t ∈ I, M.κ t ((D.plan x).terms t)) *
    ∏ y ∈ (D.plan x).present, ((D.src x).charge y + D.base x y)

theorem replay (fallback : Λ) (h : M.Hyp H P) (b0 : ∀ y, 0 ≤ b y)
    (rank : (ρ → Conf ι) → ι → ℕ)
    (inj : ∀ c, M.ok I c → Set.InjOn (rank c) (M.U I c))
    (live : ∀ c, M.ok I c → Replay.Live (M.U I c) (rank c) (M.basic I b c)
      (D.labs c) (D.need c)) :
    ∃ a : M.Assignment I b Λ, D.amount ≤ a.amount := by
  have pos (c : ρ → Conf ι) : ∀ y ∈ M.U I c, 0 ≤ M.basic I b c y := by
    intro y _
    unfold basic
    split
    · exact div_nonneg (b0 y) h.B0.le
    · exact zero_le_one
  have get (c : ρ → Conf ι) (hc : M.ok I c) :=
    Replay.build fallback (inj c hc) (pos c) (live c hc)
  choose rule fit using get
  refine ⟨Rules.assign rule fallback, Rules.amount_bound rule fallback h D.W D.plan D.src
    D.base D.pos D.label D.unique ?_⟩
  intro x hx A sub c eq hc y hy
  exact fit c hc ⟨(x,A),hx,sub,eq⟩ y hy

#print axioms replay
end Histories
end
end Short2755.Primary.RootGame.Alias29.Contacts.RootElim.Model
