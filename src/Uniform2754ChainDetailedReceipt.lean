import Uniform2754ChainDetailed
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

open Contacts
variable {u : ℕ} {D : Sparse} {p : Page}

theorem nonneg (a : Rows H u D p) (b : ℕ) (hb : b ≤ 11) (s : H → Kind)
    (hs : support D b s) (i : ℕ) : 0 ≤ table p b s i := by
  unfold table ChainGuard.withGuard
  split
  · exact ChainGuard.positive s i
  exact a.nz b (by omega) s hs i

theorem covered (a : Rows H u D p) (b : ℕ) (hb : b < 11) (s : H → Kind)
    (v : valid b s) (hs : support D b s) (i : ℕ) (hi : i ≤ 65) :
    ∃ R, Group.Cover u b s (book u D p (b+1)) i R ∧ Group.total u b s R ≤ table p b s i := by
  rw [table,ChainGuard.withGuard,if_neg hb.ne]
  exact a.check b hb s v hs i hi

theorem memo (hu : Width u) (hn : 1 ≤ Fintype.card H) (cap : Fintype.card H ≤ 28)
    (a : Rows H u D p) (root : ∀ K : Finset H, support D 0 (fun j => kind 0 (Paired.rootGroup K j))) :
    Memo (H:=H) u (support D) (table p) (fallback u) :=
  ⟨Small.Packed.Series.fallback hu hn cap,root,nonneg a,fun b _ => symm u D p b,covered a,
    ChainGuard.lastGuard (support D) (fun b s => p b (state s))⟩

-- When k>8 at the root we keep the scalar result. No Memo.root assumption is needed.
theorem receipt (hu : Width u) (hn : 1 ≤ Fintype.card H) (cap : Fintype.card H ≤ 28)
    (a : Rows H u D p) : Receipt (H:=H) u (book u D p) := by
  have scalar : Receipt (H:=H) u (fallback u) := Small.Packed.Series.fallback hu hn cap
  refine ⟨fun b hb => blendPos (nonneg a b hb) (scalar.nz b hb),?_,?_⟩
  · intro b hb s hs t i hi
    have e := (profileMono (u:=u) (b:=b) (blendLe (support D) (table p) (fallback u) (b+1)) s t i).trans
      (scalar.step b hb s hs t i hi)
    rw [book,blend]
    split
    · rename_i h
      obtain ⟨R,c,r⟩ := covered a b hb s hs h i hi
      refine le_min ((Group.toRows (symm u D p _) ?_ c t).trans r) e
      exact blendPos (nonneg a _ hb) (scalar.nz _ hb)
    exact e
  intro g i hi
  rw [book,blend]
  split
  · rename_i h
    exact le_min (ChainGuard.lastGuard (support D) (fun b s => p b (state s)) g h i hi) (scalar.last g i hi)
  exact scalar.last g i hi

#print axioms receipt
end
end Uniform2754.ChainDetailed
