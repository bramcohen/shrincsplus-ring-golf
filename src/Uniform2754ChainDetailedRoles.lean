import Uniform2754ChainDetailedCatalog
import Uniform2754ChainDetailedAsk
namespace Uniform2754.ChainDetailed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry ChainBins Paired.ChainHistory ChainCompact
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
variable {H : Type} [Fintype H] [DecidableEq H]

open ChainActive Group
variable {blob : Full.Blob} {q u b : ℕ} {p : S} {s : H → Kind} {P : Finset H}

theorem plainResult (hu : Width u) (hb : b<11) (cat : Catalog blob)
    (hk : centers s P = population s .center)
    (ks : Spill.NaturalKinds (fun j : ↥P => s j.val)) {t l : ℕ}
    (hm : P.card = population s .center+(t+l)) (hd : Full.detailed q b (state s) t l)
    (hz : b=0 → t+l=0) (hl : l≠1)
    (ok : loaded blob p q u b (state s) t l 0) (i : ℕ) (d : Fin 4) :
    activeRow u b s P t l false d (carrier p q u b) i =
      route blob p q u b (state s) i t l false := by
  have hc : population s .center+(t+l) ≤ 8 := hd.1
  have g := Small.Digits.plainBlob hk hm (by omega) ks (ordinaryCheck cat hu hb hd.2.1 hc hz)
  rw [plainBill hl hk hm d _ i g]
  change ChainActive.bill b (population s .center) t l (population s) (carrier p q u b) i
    (matrixAt blob u b (population s .center) (t+l) 0) = _
  rw [computed blob p q u b (population s) t l i 0 hb ok,
    units blob p q u b (state s) i t l false hu hb hd (by simp),askPlain _ _ _ _ _ _ _ _ _ _ hl,
    askPlain _ _ _ _ _ _ _ _ _ _ hl]
  rfl

theorem warmResult (hu : Width u) (hb : b<11) (cat : Catalog blob)
    (hk : centers s P = population s .center)
    (ks : Spill.NaturalKinds (fun j : ↥P => s j.val))
    (hm : P.card = population s .center+1) (hd : Full.detailed q b (state s) 1 0)
    (hz : 2 ≤ b) {x : ↥P} (hx : ChainActive.Unique (fun j => s j.val) x .older)
    (ok : loaded blob p q u b (state s) 1 0 1) (i : ℕ) (d : Fin 4) :
    activeRow u b s P 1 0 true d (carrier p q u b) i =
      route blob p q u b (state s) i 1 0 true := by
  have hc : population s .center+1 ≤ 8 := hd.1
  have ne : s x.val ≠ .center := by rw [show s x.val=.older from (hx x).mpr rfl];decide
  have g := Small.Digits.markedBlob (t:=0) hk hm (by omega) ks x ne
    (markedCheck (r:=1) cat hu hb (by decide) hc hz (Or.inl rfl))
  rw [warmBill hx hk hm d _ i g]
  change ChainActive.bill b (population s .center) 1 0 (population s) (carrier p q u b) i
    (matrixAt blob u b (population s .center) (1+0) 1) = _
  rw [computed blob p q u b (population s) 1 0 i 1 hb ok,
    units blob p q u b (state s) i 1 0 true hu hb hd (by simp),askWarm,askWarm]
  rfl

theorem hotResult (hu : Width u) (hb : b<11) (cat : Catalog blob)
    (hk : centers s P = population s .center)
    (ks : Spill.NaturalKinds (fun j : ↥P => s j.val)) {t : ℕ}
    (hm : P.card = population s .center+(t+1)) (hd : Full.detailed q b (state s) t 1)
    (hz : 2 ≤ b) {x : ↥P} (hx : ChainActive.Unique (fun j => s j.val) x .fresh)
    (ok : ∀ r, marker r → loaded blob p q u b (state s) t 1 r) (i : ℕ) (d : Fin 4) :
    activeRow u b s P t 1 false d (carrier p q u b) i ≤
      route blob p q u b (state s) i t 1 false := by
  have hc : population s .center+(t+1) ≤ 8 := hd.1
  have ne : s x.val ≠ .center := by rw [show s x.val=.fresh from (hx x).mpr rfl];decide
  have g : Endpoints (n:=population s .center) (t:=t) u b s P x
      (matrixAt blob u b (population s .center) (t+1)) :=
    fun _ hr => Small.Digits.markedBlob hk hm (by omega) ks x ne
      (markedCheck cat hu hb hd.2.1 hc hz hr)
  have e := hotBill hx hk hm d (carrier p q u b) i g
  have r (j : ℕ) (hj : marker j) := computed blob p q u b (population s) t 1 i j hb (ok j hj)
  rw [r 1 (by unfold marker;omega),r 2 (by unfold marker;omega),r 5 (by unfold marker;omega),
    r 6 (by unfold marker;omega)] at e
  rw [units blob p q u b _ i t 1 false hu hb hd (by simp)]
  let f := fun j high => (Full.role blob p q u b (state s) i t 1 j high:ℚ)/
      norm b (population s .center) (t+1)
  refine le_trans (le_of_eq ?_) (Small.blend_mono
    (askHot blob p q u b (state s) i t d false) (askHot blob p q u b (state s) i t d true))
  exact (show _ = 4 * activeRow u b s P t 1 false d (carrier p q u b) i / 4 by ring).trans
    ((congrArg (· / 4) e).trans (combineBlend d _ _ f))
#print axioms hotResult
end
end Uniform2754.ChainDetailed
