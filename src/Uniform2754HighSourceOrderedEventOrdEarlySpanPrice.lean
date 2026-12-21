import Uniform2754HighSourceOrderedEventOrdEarlyClear
import Uniform2754HighSourceOrderedEventOrdEarlySkip

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Partition
open Finset RunChain ForestMass
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000

def Cap (k β : ℕ) (raw : Site → ℕ) (x : Site) (a : Skeleton.Span)
    (v : Scan.Input) (last : Prop) : Prop :=
  let l := gapSites x a
  if last then ∀ i, gap k β raw l i 0 + gap k β raw l i 2 ≤ v.coeff false i 0
  else ∀ f i j, block k β raw l (sh^[a.stop] x) f i j ≤ v.coeff f i j

variable {path : ℕ → Site} {bit b : ℕ → Bool} (hp : ∀ t, path (t+1) = step (path t) (bit t))
  (hb : ∀ i, 7 ≤ i → i ≤ 12 → bit i = b i)
  {t k β : ℕ} (hl : 11 ≤ t) (hu : t ≤ 13) {a : Skeleton.Span}
  {d : ℕ → ℚ} {s : Pin → ℝ} {raw : Site → ℕ} {v : Scan.Input} {A : Finset Pin}
local notation "root" => rt path bit (t-1)

include hp hb hl hu in
theorem price (hk : 0 < k) (hn : ∀ i, 0 ≤ d i) (hr : ∀ p, 0 ≤ s p)
    (hd : (1 + (d t : ℝ)) * k ≤ (β : ℝ)) (hw : ∀ y, s (t,y) * k ≤ (raw y : ℝ))
    (ha : A ⊆ window path bit) (hs : Skeleton.clear b t a)
    {last : Prop} (he : last → a.stop = 2049) (hc : Cap k β raw root a v last)
    (i j : Scan.State) (hj : last → j = 0) (u : Env)
    (hf : last → v.flag = none)
    (hy : ¬last → Gate.matchesBit v.scope u v.flag (decide ((t,sh^[a.stop] root) ∈ A))) :
    ∃ f, Gate.matchesBit v.scope u v.flag f ∧
      Scan.product (matrix d s A t) (spanSites root a) i j * k ≤ (v.coeff f i j : ℝ) := by
  have hg : ∀ y ∈ gapSites root a, (t,y) ∉ A :=
    fun y h hm => gap_empty hp hb hl hu hs y h (ha hm)
  rw [span_sites]
  unfold Cap at hc
  by_cases h : last
  · simp only [if_pos h] at hc
    have hx : (t,sh^[a.stop] root) ∉ A := by
      intro hm
      have hp' := ((mem_window path bit _ _).mp (ha hm)).2.2.1
      apply hp'
      rw [pos_iterate,he h,show (↑(2049 : ℕ) : Position) = 0 by decide,add_zero]
      exact (pos_root path bit hp (by omega) (by omega) _).mp
        (by rw [fullRoots,if_pos (by omega)]; exact mem_singleton_self _)
    rw [hj h]
    exact ⟨false,by simp [hf h,Gate.matchesBit,Gate.get],
      (suffix_bound hx (gap_bound hk hn hr hd hw hg) i).trans (by exact_mod_cast hc i)⟩
  simp only [if_neg h] at hc
  exact ⟨_,hy h,(block_bound hk hn hr hd hw hg (sh^[a.stop] root) i j).trans
    (Nat.cast_le.mpr (hc _ i j))⟩

#print axioms price
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Partition
