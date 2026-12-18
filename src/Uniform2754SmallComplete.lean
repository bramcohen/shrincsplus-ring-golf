import Uniform2754SmallWire
namespace Uniform2754.Small.Packed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry Reentry.ChainBins Reentry.ChainBins.Group Reentry.Paired.ChainHistory
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 15000
variable {H : Type} [Fintype H] [DecidableEq H] {low : Low} {v : Bank} {u b : ℕ}

/-- Only the baseline histogram through active count eight remains as a
local hypothesis. Every other scalar price is obtained from the bank. -/
def LowMass (H : Type) [Fintype H] [DecidableEq H] (low : Low) (v : Bank) (u : ℕ) :=
  ∀ b < 11, ∀ s : H → Kind, valid b s →
  ∀ A W L : Finset H, A ⊆ pool s .free → W ⊆ pool s .older → L ⊆ pool s .fresh →
    let k := size s .center
    let m := A.card + W.card + L.card
    k+m ≤ 8 →
    Spill.scalarBill u b s A W L (111/100) (bound v u (b+1)) true ≤
      bill (low (shape u b) k m) (v u (b+1)) (k+m) (denominator u b k m) U0

theorem radius_proof (ok : Issued low (Fintype.card H) v) (hu : Width u)
    (hn : Fintype.card H ≤ 28) (hmass : LowMass H low v u) (hb : b<11)
    (s : H → Kind) (hs : valid b s) :
    Spill.Radius u b s (111/100) (bound v u (b+1))
      (radius low (Fintype.card H) v u b (size s .center)) 8 := by
  have bal := sizes s
  have hk : size s .center ≤ Fintype.card H := by omega
  have fit : (pool s .free).card + (pool s .older).card + (pool s .fresh).card ≤
      Fintype.card H-size s .center := by
    change size s .free + size s .older + size s .fresh ≤ _
    omega
  apply Spill.radius
  · intro m hm cut
    exact large ok hu hn hb hk (hm.trans fit) cut
  intro A W L ha hw hl cut
  have h := upper (ok u b hu hb) _ _
    hk ((Nat.add_le_add (Nat.add_le_add (card_le_card ha) (card_le_card hw))
      (card_le_card hl)).trans fit)
  change size s .center + (A.card+W.card+L.card) ≤ 8 at cut
  rw [hist,if_pos cut] at h
  exact (hmass b hb s hs A W L ha hw hl cut).trans h

theorem complete (ok : Issued low (Fintype.card H) v) (hu : Width u)
    (hn : Fintype.card H ≤ 28) (pass : endCheck (Fintype.card H) v = true)
    (hmass : LowMass H low v u) :
    Receipt (H:=H) u (fun b => scalarTable (111/100) (bound v u b)) := by
  apply scalar_receipt (data ok hu) _ (guard hu hn pass)
  intro b hb s hs i _
  exact Spill.cover (by norm_num) ((data ok hu).pos _ hb)
    (fun _ _ => le_rfl) (radius_proof ok hu hn hmass hb s hs) i

#print axioms complete
end
end Uniform2754.Small.Packed
