import Uniform2752InteriorBandSmallColumn
import Uniform2752InteriorBandSmallEnds
import Uniform2752InteriorBandSieve

/-! Apply the ordered-list lower bound to occupied markers on
the actual tape, for any valid lower bound on blocked cells. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
open Finset Large
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {H : Type} {p : Tapes H} {f : FrameOf} {t : ℕ} {S : Finset Arc}

def occupied (f : FrameOf) (p : Tapes H) (t : ℕ) : Finset Marker :=
  univ.filter fun x => ∃ l, f.marker p t (6+x.1.val) x.2.val l

theorem aligned (S : Finset Arc) : Aligned (gaps S) := by
  intro z hz
  obtain ⟨hz,absent⟩ := mem_filter.mp hz
  obtain ⟨lo,hi⟩ := mem_Ico.mp hz
  refine ⟨lo,hi,fun le => ?_,fun ge => ?_⟩
  · rw [show z.toNat / 4 = (0:ℤ).toNat / 4 by omega] at absent
    exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),absent⟩
  rw [show z.toNat / 4 = (511:ℤ).toNat / 4 by omega] at absent
  exact mem_filter.mpr ⟨mem_Ico.mpr (by omega),absent⟩

theorem hit (eq : covered S = covered (pool f p t)) {z : ℤ} (hz : z ∈ gaps S)
    (block : f.blocked p t 9 z) :
    ∃ x ∈ occupied f p t, x.2.val ≤ 2^(6+x.1.val) ∧ z ∈ segment x := by
  obtain ⟨i,lo,hi,x,l,mark,cov⟩ := late_marker eq hz block
  have xx := mark.1
  have up := mark.2.1
  unfold Geometry.size at up
  have nat : x.toNat ≤ 2^i := by exact_mod_cast (show (x.toNat : ℤ) ≤ 2^i by omega)
  have top : 2^i ≤ 256 := (Nat.pow_le_pow_right (by decide) (show i ≤ 8 by omega) :
    (2:ℕ)^i ≤ 2^8)
  let y : Marker := (⟨i-6,by omega⟩,⟨x.toNat,by omega⟩)
  have e : 6+(i-6) = i := by omega
  refine ⟨y,mem_filter.mpr ⟨mem_univ _,l,?_⟩,?_,?_⟩
  · simpa [y,e,Int.toNat_of_nonneg xx] using mark
  · simpa [y,e] using nat
  apply mem_Ico.mpr
  interval_cases i <;> norm_num [y,radius,FrameOf.covers,Geometry.size,Int.toNat_of_nonneg xx] at cov ⊢ <;> omega

theorem positive (eq : covered S = covered (pool f p t)) (k c : ℕ)
    (budget : c ≤ ((gaps S).filter fun z => f.blocked p t 9 z).card - 4 * eta (gaps S))
    (legal : k = 0 ∨ 8 * ((k:ℚ)-1) ≤ c) :
    ∏ d ∈ range k, ((c : ℚ) - 8*d) ≤ ordSum (weight (gaps S)) k (occupied f p t) := by
  apply ordSum_ge _ (by norm_num) (weight_nonneg _) (weight_cap _) _ _ _ _ legal
  refine le_trans (Nat.cast_le.mpr budget) (lower (aligned S) _ (filter_subset _ _) ?_)
  exact fun _ hz => hit eq (mem_filter.mp hz).1 (mem_filter.mp hz).2

theorem demand_positive [Fintype H] (j : ℕ) (hj : j ≤ 27)
    (joined : Joined p (46-(j+1)) (j+1) f.site) (unseen : ¬ Visited p (j+1) f.site)
    (K : ℕ → ℕ) (known : ∀ s, 1 ≤ s → s ≤ 43 → (Wave.known p s).card ≤ K s)
    (eq : covered S = covered (pool f p (j+1))) (k c : ℕ)
    (budget : c ≤ demand K (Fintype.card H) (fun h => (resid h (gaps S)).card) -
      4 * eta (gaps S))
    (legal : k = 0 ∨ 8 * ((k:ℚ)-1) ≤ c) :
    ∏ d ∈ range k, ((c : ℚ) - 8*d) ≤ ordSum (weight (gaps S)) k (occupied f p (j+1)) :=
  positive eq k c (budget.trans (Nat.sub_le_sub_right
    (demand_bound j hj joined unseen K known S) _)) legal

#print axioms demand_positive
#print axioms positive
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve.Small
