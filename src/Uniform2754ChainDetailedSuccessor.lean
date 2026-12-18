import Uniform2754ChainDetailedRates
import Uniform2754ChainActiveResponse
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

open ChainBins.Group

theorem census (s : H → Kind) :
    (pool s .free).card + Mix.count (state s) = Fintype.card H := by
  have e := Small.sizes s
  change Small.size s .free + (Small.size s .center + Small.size s .one + Small.size s .two +
    Small.size s .fresh + Small.size s .older) = _
  omega

theorem free (s : H → Kind) : (pool s .free).card = Fintype.card H - Mix.count (state s) := by
  have := census s
  omega

def scalar (q u b : ℕ) (s : Mix.State) :=
  Small.Packed.bound (Small.Packed.Series.bank q) u b s.k * Small.factor (111/100) s.x s.y s.h s.w

def live (p : ChainCompact.Page.Store) (q u b : ℕ) (s : Mix.State) (i : ℕ) :=
  if ChainCompact.Page.support p q b s then min (ChainCompact.Page.price p q b s i) (scalar q u b s)
  else scalar q u b s

def nextTable (p : ChainCompact.Page.Store) (q u b : ℕ) : CountTable :=
  fun v => live p q u b (End.asState v)

theorem terminal (p : ChainCompact.Page.Store) (s : H → Kind) (i : ℕ) :
    ChainGuard.dyadicTable s i = ChainCompact.Page.price p (Fintype.card H) 11 (state s) i := by
  rw [ChainCompact.Page.price,if_pos rfl,ChainCompact.Page.terminal,←free]
  rfl

theorem bookEq (p : ChainCompact.Page.Store) (q u b : ℕ) (e : Fintype.card H=q) :
    book (H:=H) u (ChainCompact.Page.support p q) (ChainCompact.Page.price p q) b =
      counted (nextTable p q u b) := by
  subst q
  funext s i
  have h : table (ChainCompact.Page.price p (Fintype.card H)) b s i =
      ChainCompact.Page.price p (Fintype.card H) b (state s) i := by
    rw [table,ChainGuard.withGuard]
    split
    · subst b; exact terminal p s i
    rfl
  simp only [book,blend,support,h,counted,nextTable,live]
  rfl

def charge (p : ChainCompact.Page.Store) (q u b : ℕ) (s : Mix.State)
    (i t l : ℕ) (M : ChainActive.Matrix) :=
  ChainActive.contract (s.k+(t+l)) M (fun a c j =>
    live p q u (b+1) (Mix.next s t l ⟨c,a,0⟩) (ChainActive.lane i (t+l) j)) /
    ChainActive.denom b s.k (t+l)

theorem charged (p : ChainCompact.Page.Store) (q u b : ℕ) (s : H → Kind)
    (i t l : ℕ) (M : ChainActive.Matrix) :
    ChainActive.bill b (population s .center) t l (population s)
      (nextTable p q u (b+1)) i M = charge p q u b (state s) i t l M := by
  simp only [charge,state,End.move,ChainActive.bill,nextTable]
  rfl
#print axioms charged
#print axioms bookEq
end
end Uniform2754.ChainDetailed
