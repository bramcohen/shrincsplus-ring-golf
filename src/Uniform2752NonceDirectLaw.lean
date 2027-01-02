import Uniform2752NonceColumnExchange

/-! NonceDirectLaw2752. -/
namespace Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open ShrincsGolf
open Short2755.Primary.RootGame.Alias29.External.Projection (Coins)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

namespace DirectColumn

variable {E B : Type} {D : Finset Query} {coins : E → Coins} {orig : E → Tables D}

namespace Coordinates
variable (C : Coordinates E B coins orig)

def fibre (c : Coins) (y : Tables D) :
    {w : E × Tables D // (coins w.1,C.sample w.1 w.2) = (c,y)} ≃
      {e : E // (coins e,orig e) = (c,y)} × Tables D where
  toFun w := (⟨(C.perm w.val).1,(C.read_perm w.val).trans w.property⟩,(C.perm w.val).2)
  invFun t := ⟨C.perm.symm (t.1.val,t.2),by
    rw [← C.read_perm (C.perm.symm (t.1.val,t.2)),Equiv.apply_symm_apply]
    exact t.1.property⟩
  left_inv w := Subtype.ext (C.perm.symm_apply_apply w.val)
  right_inv t := by
    have eq := C.perm.apply_symm_apply (t.1.val,t.2)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst eq)) (congrArg Prod.snd eq)

theorem count [Fintype E] (c : Coins) (y : Tables D) :
    Fintype.card {w : E × Tables D // (coins w.1,C.sample w.1 w.2) = (c,y)} =
      Fintype.card {e : E // (coins e,orig e) = (c,y)} * Fintype.card (Tables D) := by
  rw [Fintype.card_congr (C.fibre c y),Fintype.card_prod]

#print axioms count
end Coordinates

variable {K V : Type} [Fintype E] {live : E → Prop}
    (P : Template K V live) (original : E → Half → Half → Tables D)
    (C : ∀ i j : Half, Coordinates E B coins (fun e => original e i j))

theorem directLaw
    (mask : ∀ i j (u : {e // live e}),
      let p := (C i j).split u.val
      (C i j).mask p.1 p.2 = P.mask i j D u)
    (fixed : ∀ i j (u : {e // live e}),
      let p := (C i j).split u.val
      ∀ q, ¬ P.mask i j D u q → (C i j).physical p.1 p.2 q = P.fixedTable i j D u q) :
    Nonempty (ColumnLaw P coins original) := by
  refine ⟨⟨fun i j => (C i j).sample,?_,fun i j => (C i j).count⟩⟩
  intro i j u z
  funext q
  dsimp only [Coordinates.sample]
  rw [mask i j u]
  by_cases hit : P.mask i j D u q
  · simp only [overlay,if_pos hit]
  · simp only [overlay,if_neg hit]
    exact fixed i j u q hit

#print axioms directLaw
end DirectColumn
end
end Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
