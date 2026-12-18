import Uniform2754SmallCertified
import Uniform2754ChainGuardFinish
import Uniform2754ChainCompactEndGrid
import Uniform2754ChainBinsBlend
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

abbrev Page := ℕ → Mix.State → ℕ → ℚ
abbrev Sparse := ℕ → Mix.State → Prop

def state (s : H → Kind) := End.asState (population s)
def support (D : Sparse) : Support H := fun b s => D b (state s)
def table (p : Page) : ℕ → Table H := ChainGuard.withGuard (fun b s => p b (state s))
def fallback (u : ℕ) : ℕ → Table H := fun b =>
  Small.scalarTable (111/100) (Small.Packed.bound (Small.Packed.Series.bank (Fintype.card H)) u b)
def book (u : ℕ) (D : Sparse) (p : Page) : ℕ → Table H :=
  blend (support D) (table p) (fallback u)

structure Rows (H : Type) [Fintype H] [DecidableEq H] (u : ℕ) (D : Sparse) (p : Page) : Prop where
  nz : ∀ b < 11, ∀ s : H → Kind, D b (state s) → ∀ i, 0 ≤ p b (state s) i
  check : ∀ b < 11, ∀ s : H → Kind, valid b s → D b (state s) → ∀ i, i ≤ 65 →
    ∃ R, Group.Cover u b s (book u D p (b+1)) i R ∧ Group.total u b s R ≤ p b (state s) i

omit [DecidableEq H] in
theorem invariant (s : H → Kind) (e : Equiv.Perm H) : state (s ∘ e) = state s := by
  apply congrArg End.asState
  funext c
  exact Small.size_perm s e c

theorem symm (u : ℕ) (D : Sparse) (p : Page) (b : ℕ) :
    Group.Symm (H:=H) (book u D p b) := by
  refine blendSymm (fun e s => by simp [support,invariant]) ?_ (Small.scalar_symm _ _)
  unfold table ChainGuard.withGuard
  split
  · exact ChainGuard.symmetric
  intro e s
  exact congrArg (p b) (invariant s e)
end
end Uniform2754.ChainDetailed
