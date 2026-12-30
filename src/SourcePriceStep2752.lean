import SourceDeletion2752

/-! SourceLoadProjection2752.md. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow PhysicalSum.ChainRim.PackedRow.MenuDP
open Polynomial
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000

namespace FoldFees
open RetainBatch2752 (Batch value append_eq expand expand_eq radix_eq)

open RetainBatch2752 (adaptive adaptive_eq)

def PrefixFit (p : ℕ) (s : Marked) : Prop :=
  s.one ≤ s.base.one ∧ s.two ≤ s.base.two ∧ s.three ≤ s.base.three ∧
    (1 ≤ p → s.base.three = 0) ∧ (2 ≤ p → s.base.two = 0) ∧ (3 ≤ p → s.base.one = 0)

def Projects (p q a : ℕ) (F G : Marked → ℕ) : Prop :=
  ∀ s, PrefixFit p s → F s = projection q s.base.size * a * G s

variable {p q a : ℕ} {F G : Marked → ℕ} {s : Marked}

private theorem fit_after (hp : p < 3) (hs : PrefixFit (p+1) s)
    {t e f j g : ℕ} (ht : t ≤ s.two) (he : e ≤ s.base.two-s.two)
    (hj : j ≤ s.base.lit+(t+e+f)) (hg : g ≤ s.base.lit+(t+e+f)-j) :
    PrefixFit p (s.step j (t+e+f) (t+e) t g) ∧
      (s.step j (t+e+f) (t+e) t g).base.size = s.base.size+f := by
  obtain ⟨one,two,_,h3,h2,h1⟩ := hs
  have empty := h3 (by omega)
  simp only [PrefixFit, Marked.step, Counts.advance, Counts.size]
  refine ⟨⟨hg,one,by omega,?_,?_,?_⟩,by omega⟩
  · intro h
    have := h2 (by omega)
    omega
  · intro h
    exact h1 (by omega)
  · intro h
    omega

theorem Projects.pair (h : Projects p q a F G) (hp : p < 3) (hs : PrefixFit (p+1) s)
    (k : Fin 3) (b : Fin 11) {t e : ℕ} (ht : t ≤ s.two) (he : e ≤ s.base.two-s.two)
    (f : ℕ) :
    pairNat shelf k b s F (t+e+f) (t+e) t =
      projection q (s.base.size+f) * a * pairNat shelf k b s G (t+e+f) (t+e) t := by
  by_cases small : t+e+f < 26
  · simp only [pairNat, if_pos small, Finset.mul_sum]
    refine sum_congr rfl ?_
    intro j hj
    rw [mem_range] at hj
    have step (g : ℕ) (hg : g ≤ s.base.lit+(t+e+f)-j) :
        F (s.step j (t+e+f) (t+e) t g) =
          projection q (s.base.size+f) * a * G (s.step j (t+e+f) (t+e) t g) := by
      obtain ⟨ok,sz⟩ := fit_after hp hs (f := f) (j := j) ht he (by omega) hg
      rw [h _ ok, sz]
    rw [step 0 (Nat.zero_le _), Nat.mul_add]
    apply congrArg₂ Nat.add
    · ac_rfl
    · by_cases full : j = s.base.lit+(t+e+f)
      · simp [aTick, full]
      · rw [step 1 (by omega)]
        ac_rfl
  · simp [pairNat, small]

def priceStep (k : Fin 3) (b : Fin 11) (n : ℕ) (T : Marked → ℕ) (x : Marked) :=
  planNat x (n-x.base.size) n (ratio k b).1 (ratio k b).2 (pairNat shelf k b x T)

private theorem zero_dual (F : ℕ → ℕ → ℕ) : dualNat 0 0 F = F 0 0 := by
  simp [dualNat,scanNat]

theorem Projects.step (h : Projects p q a F G) (hq : q ≤ 28) (hp : p < 3)
    (k : Fin 3) (b : Fin 11) :
    Projects (p+1) q ((ratio k b).2^(28-q) * a)
      (priceStep k b 28 F) (priceStep k b q G) := by
  intro x hx
  have z := hx.2.2.2.1 (by omega)
  have z' : x.three = 0 := by
    have := hx.2.2.1
    omega
  simp only [priceStep,planNat,z,z',zero_dual,Nat.add_zero]
  apply projection_dual
  intro t ht e he
  apply projection_free hq
  intro f _
  exact h.pair hp hx k b ht he f

#print axioms PrefixFit
#print axioms Projects
#print axioms fit_after
#print axioms Projects.pair
#print axioms priceStep
#print axioms zero_dual
#print axioms Projects.step
end FoldFees
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Retain2752
