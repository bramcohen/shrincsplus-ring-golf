import Uniform2754SmallSeed
import Uniform2754SmallFinish
import Uniform2754ChainBinsPacked
import Uniform2754ChainGuardLast
namespace Uniform2754.Small.Packed
open Finset Short2755.Primary.RootGame.Alias29
open Reentry Reentry.ChainBins Reentry.ChainBins.Group Reentry.Paired.ChainHistory
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
section
def Issued (low : Low) (n : ℕ) (v : Bank) :=
  ∀ u b, Width u → b<11 → test low n v u b = true

def endCheck (n : ℕ) (v : Bank) : Bool :=
  ([16,32,64] : List ℕ).all fun u => (List.range (n+1)).all fun k =>
    decide (v u 11 k = ChainGuard.seed k (n-k))

theorem denom_rate {u : ℕ} (hu : Width u) (b : ℕ) (hb : b<11) :
    0 < Packed.den u b ∧ rFee u b = (Packed.num u b:ℚ)/Packed.den u b := by
  have all : ∀ i : Fin 11, 0 < Packed.den u i ∧ rFee u i = (Packed.num u i:ℚ)/Packed.den u i := by
    rcases hu with rfl|rfl|rfl <;> decide +kernel
  exact all ⟨b,hb⟩

variable {low : Low} {n u b : ℕ} {v : Bank}
theorem data (ok : Issued low n v) (hu : Width u) :
    ScalarData n u (111/100) (bound v u) (radius low n v u) where
  hd := by norm_num
  rate b hb := by rw [(denom_rate hu b hb).2]; positivity
  pos _ _ _ _ := by unfold bound; positivity
  nz b _ k _ i := nonneg ..
  price b hb k hk j hj := by
    obtain ⟨hq,r⟩ := denom_rate hu b hb
    rw [r]
    exact price hq (show block n (Packed.num u b) (Packed.den u b)
      (hist low u b) (denominator u b) (v u b) (v u (b+1)) = true from ok u b hu hb) k hk j hj

theorem large (ok : Issued low n v) (hu : Width u) (hn : n ≤ 28)
    (hb : b<11) {k m : ℕ} (hk : k ≤ n) (hm : m ≤ n-k) (cut : 8 < k+m) :
    Spill.overflow u b (111/100) (bound v u (b+1)) k m ≤ radius low n v u b k m := by
  apply Spill.highBound (n:=n) (p:=Packed.num u b) (q:=Packed.den u b)
    (a:=hist low u b) (d:=denominator u b) (T:=v u b) (t:=v u (b+1))
    u b (ok u b hu hb) hn k hk m hm
  · rw [hist,if_neg (by omega)]
    rfl
  · rw [denominator,if_neg (by omega)]

variable {H : Type} [Fintype H] [DecidableEq H]
theorem guard (hu : Width u) (hn : Fintype.card H ≤ 28)
    (pass : endCheck (Fintype.card H) v = true) (g : H → Paired.Status) :
    tightPrice g false ≤ bound v u 11 (ChainBins.count g) *
      (111/100)^((cohort g .fresh).card+(cohort g .older).card) := by
  have hu' : u ∈ ([16,32,64] : List ℕ) := by simpa [Width] using hu
  unfold endCheck at pass
  have e := List.all_eq_true.mp pass u hu'
  have hk : ChainBins.count g ≤ Fintype.card H := card_le_univ _
  have ex := of_decide_eq_true (List.all_eq_true.mp e (ChainBins.count g)
    (List.mem_range.mpr (Nat.lt_succ_of_le hk)))
  rw [bound,ex]
  exact ChainGuard.seedLast hn g

#print axioms large
#print axioms data
#print axioms guard
end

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
