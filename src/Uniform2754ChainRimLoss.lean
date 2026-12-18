import Uniform2754OrdinaryHistoryProbePickBandsBreach
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam.PhysicalSum.Bands
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
variable {H : Type} [Fintype H] [DecidableEq H] {u b k : ℕ}

namespace Cohorts.ChainRim
variable {g : H → Status} {r : H → Run}


def lossRoll (u k n : ℕ) (E : Fin 11 → Marked → ℚ) : ℕ → Marked → ℚ
  | 0 => fun s => max 0 (E 7 s)
  | p+1 => fun s =>
      let b : Fin 11 := ⟨7-(p+1),by omega⟩
      max 0 (taggedEstimate u k n b ∅ s
        (fun j m t c z => lossRoll u k n E p (s.step j m t c z)) + E b s)

theorem lossNN (u k n : ℕ) (E : Fin 11 → Marked → ℚ) (p : ℕ) (s : Marked) :
    0 ≤ lossRoll u k n E p s := by
  cases p <;> rw [lossRoll] <;> exact le_max_left ..

def LossChecks (u k : ℕ) (d : Fin 4) (C : RowCost H) (j : Band) (E : Fin 11 → Marked → ℚ) :=
  ∀ b : Fin 11,b.val ≤ 7 → ∀ g,Well b.val g → firstLoss u k d C j b g ≤ E b (detail b.val g)

theorem lossBound (hu : Width u) {d : Fin 4} {C : RowCost H} {j : Band} (hj : 3 ≤ j.val)
    {E : Fin 11 → Marked → ℚ} (cert : LossChecks u k d C j E)
    (p a : ℕ) (hp : p ≤ 7) (h : Well (7-p) g) :
    run u k d C j p a false false g ≤ lossRoll u k (Fintype.card H) E p (detail (7-p) g) := by
  induction p generalizing a g with
  | zero =>
    rw [firstExit _ _ _ _ _ hj,lossRoll]
    exact (cert 7 (by decide) g h).trans (le_max_right ..)
  | succ p ih =>
    let b : Fin 11 := ⟨7-(p+1),by omega⟩
    have eq : 7-(b.val+1)=p := by dsimp only [b];omega
    let next := fun _ : ℕ => lossRoll u k (Fintype.card H) E p
    have step (f : Bits 4) := stepBreach u k b d C j hj g a (stencil b.val f)
    simp only [eq] at step
    rw [run,lossRoll]
    change avg (fun f => Bands.step u b.val k (stencil b.val f) (run u k d C j p)
      false false g a) ≤ _
    simp only [step]
    rw [avgPlus,avgConst]
    refine le_trans ?_ (le_max_right ..)
    refine add_le_add ?_ ?_
    · refine le_trans ?_ ((taggedFollow b h u k a next).trans_le
        (tagBound hu b h ∅ k _ (fun _ _ _ _ _ => lossNN ..)))
      refine pricedMono _ _ _ _ _ _ _ fun r hr _ => ?_
      have valid := wellStep (b:=b.val) h r hr
      unfold next
      rw [show b.val+1=7-p by dsimp only [b];omega] at valid ⊢
      exact ih _ (by omega) valid
    have small : b.val < 7 := by dsimp only [b];omega
    have e := cert b small.le g h
    rw [firstLoss,if_neg small.ne] at e
    exact e


def lossInitial (u k n : ℕ) (E : Fin 11 → Marked → ℚ) (i : ℕ) :=
  lossRoll u k n E 7 ⟨⟨i,0,0,0⟩,0,0,0⟩

theorem lossRoot (hu : Width u) {d : Fin 4} {C : RowCost H} {j : Band} (hj : 3 ≤ j.val)
    {E : Fin 11 → Marked → ℚ} (cert : LossChecks u k d C j E) :
    root u k d C j ≤ rootMix u (Fintype.card H) (lossInitial u k (Fintype.card H) E) := by
  unfold root Paired.normalized Paired.numerator
  change (∑ K : Finset H, (((u-1:ℕ):ℚ)^(Fintype.card H-K.card))*run u k d C j 7 0 false false (Paired.rootGroup K))/(u:ℚ)^Fintype.card H ≤ _
  apply rootCompare
  intro K
  have zero : detail 0 (Paired.rootGroup K) = ⟨⟨K.card,0,0,0⟩,0,0,0⟩ := by
    simp [detail,stable,marks]
  unfold lossInitial
  rw [← zero]
  exact lossBound hu hj cert 7 0 (by decide) (wellRoots K)

abbrev LossDeck := Fin 3 → ℕ → Fin 4 → Fin 11 → Marked → ℚ

def lossRate (E : LossDeck) : Rates := fun k i =>
  if i.val+1 ≤ 2 then 0 else ∑ d : Fin 4, Load.unitCap k *
    rootMix (Event.width k) (i.val+1) (lossInitial (Event.width k) 26 (i.val+1) (E k (i.val+1) d))

theorem lossBill (C : Costs) {j : Band} (hj : 3 ≤ j.val) (E : LossDeck)
    (cert : ∀ k n, 3 ≤ n → n ≤ 28 → ∀ d,
      LossChecks (Event.width k) 26 d (C k n d) j (E k n d)) :
    tableCost (bill C 26 j) ≤ tableCost (lossRate E) := by
  apply tableMono
  intro k i
  unfold bill lossRate
  split
  · exact le_rfl
  refine sum_le_sum fun d _ => mul_le_mul_of_nonneg_left ?_ (Load.capPos k)
  have hu : Width (Event.width k) := by fin_cases k <;> unfold Width <;> decide
  have p := lossRoot hu hj (cert k (i.val+1) (by omega) (by omega) d)
  rw [Fintype.card_fin] at p
  exact p

#print axioms lossBill
end Cohorts.ChainRim
end Seam.PhysicalSum.Bands
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple

