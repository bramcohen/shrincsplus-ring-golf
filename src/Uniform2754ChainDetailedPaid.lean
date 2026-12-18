import Uniform2754ChainDetailedCatalog
import Uniform2754ChainCompactFullQuote
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]


def Paid (blob : Full.Blob) (p : S) (q u b : ℕ) :=
  ∀ s, ChainCompact.Page.support p q b s → Available blob p q u b s ∧
    (∀ i < 66, ∀ high, ChainCompact.Page.present p q b s high →
      Full.accepts blob p q u b s i high = true)

def Certified (blob : Full.Blob) (a : Archive) :=
  ∀ q, 1 ≤ q → q ≤ 28 → ∀ u, Width u → ∀ b < 11, Paid blob (a q u) q u b

theorem bill {blob : Full.Blob} {p : S} {q u b : ℕ} {s : H → Kind} (hu : Width u) (hb : b<11)
    (eq : Fintype.card H = q) (i : ℕ) (hi : i ≤ 65)
    (hc : ChainCompact.Page.support p q b (state s)) (ok : Paid blob p q u b) :
    Group.total u b s (route blob p q u b (state s) i) ≤
      ChainCompact.Page.price p q b (state s) i := by
  rw [Group.total,free,eq]
  exact (quoted q u b (Full.A u b (state s).k) (state s)
    (Full.prices blob p q u b (state s) i) hc.2.1 hu hb).trans
      (Full.bound blob p q u b (state s) i hu hb hc ((ok _ hc).2 i (by omega)))
#print axioms bill
end
end Uniform2754.ChainDetailed
