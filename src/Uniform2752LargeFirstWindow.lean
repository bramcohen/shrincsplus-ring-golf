import Uniform2752LargeFirstChoices
import Uniform2752InteriorFoldCaps
namespace Short2755.Primary.RootGame.Alias29.Contacts.Sieve
open Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

theorem resid_grow (h : ℕ) (G : Finset ℤ) :
    (resid (h+1) G).card ≤ (resid h G).card * 2 := by
  suffices resid (h+1) G ⊆ resid 1 (resid h G) from
    (card_le_card this).trans (by simpa using card_resid_le 1 (resid h G))
  intro z hz
  obtain ⟨⟨x,t⟩,ht,rfl⟩ := mem_image.mp hz
  obtain ⟨hx,ht⟩ := mem_product.mp ht
  change t ∈ range (2^(h+1)) at ht
  rw [mem_range,pow_succ] at ht
  let y := (2^h*x + ((t/2 : ℕ) : ℤ)) % 2049
  have hy : y ∈ resid h G := mem_image.mpr ⟨(x,t/2),
    mem_product.mpr ⟨hx,mem_range.mpr (by omega)⟩,rfl⟩
  refine mem_image.mpr ⟨(y,t%2),mem_product.mpr ⟨hy,mem_range.mpr (by simp;omega)⟩,?_⟩
  change (2^1*y + ((t%2 : ℕ) : ℤ)) % 2049 = (2^(h+1)*x + (t : ℤ)) % 2049
  rw [pow_one,pow_succ,mul_comm ((2:ℤ)^h),mul_assoc]
  unfold y
  omega

theorem resid_extend (r d : ℕ) (G : Finset ℤ) :
    (resid (r+d) G).card ≤ (resid r G).card * 2^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ,← mul_assoc]
    exact (resid_grow (r+d) G).trans (Nat.mul_le_mul_right 2 ih)

/-- After the last real turn only the image cardinality doubles.
The cap hypothesis concerns numbers alone. -/
theorem extended_price (G : Finset ℤ) (h r q blocked K cap : ℕ) (hr : r ≤ h)
    (raw : (resid r G).card + q ≤ K + q * 2^r + 2^r * blocked)
    (fit : (K + q * (2^r - 1)) * 2^(h-r) ≤ cap) :
    ((resid h G).card - cap + (2^h - 1)) / 2^h ≤ blocked := by
  have one : 1 ≤ (2:ℕ)^r := Nat.one_le_pow r 2 (by decide)
  have sub : q * (2^r - 1) + q = q * 2^r := by
    have hq := Nat.mul_le_mul_left q one
    rw [Nat.mul_one] at hq
    rw [Nat.mul_sub, Nat.mul_one, Nat.sub_add_cancel hq]
  have le : (resid r G).card ≤ K + q * (2^r - 1) + 2^r * blocked := by omega
  have bound := (resid_extend r (h-r) G).trans (Nat.mul_le_mul_right _ le)
  rw [Nat.add_sub_of_le hr,add_mul,mul_right_comm ((2:ℕ)^r),← pow_add,Nat.add_sub_of_le hr] at bound
  have p : 0 < (2:ℕ)^h := by positivity
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul p, Nat.succ_mul, Nat.mul_comm blocked]
  omega

namespace Small
open Large Reentry.LargePort.FirstCover

def windowDemand (C : ℕ → ℕ) (S : Finset Arc) :=
  (Icc 2 6).sup fun h => ((resid h (gaps S)).card - C h + (2^h - 1)) / 2^h

def fitsWindow (K C : ℕ → ℕ) (q j : ℕ) : Prop :=
  ∀ h ∈ Icc 2 6, let r := min h (36-j);
    (K (j+10+r) + q * (2^r - 1)) * 2^(h-r) ≤ C h

/-- Both date bands use the same charge. No join is read past turn 46. -/
theorem window_choices {H : Type} [Fintype H] {p : Tapes H} {f : FrameOf} {S : Finset Arc}
    (j : ℕ) (hj : j < 36)
    (joined : Joined p (46-(j+1)) (j+1) f.site) (unseen : ¬ Visited p (j+1) f.site)
    (K C : ℕ → ℕ) (known : Wave.Caps p K) (fit : fitsWindow K C (Fintype.card H) j)
    (eq : covered S = covered (pool f p (j+1))) (k c : ℕ)
    (budget : c ≤ windowDemand C S - 4 * eta (gaps S))
    (legal : k = 0 ∨ 8*(k-1) < c) (pay : List Marker → ℚ)
    (covers : ∀ xs, xs.length = k → xs.Nodup →
      (∀ x ∈ xs, x ∈ occupied f p (j+1)) → 1 ≤ pay xs) :
    1 ≤ choices (fun x => (part (gaps S) x).card) k c (occupied f p (j+1)) pay := by
  refine occupied_choices eq k c (budget.trans (Nat.sub_le_sub_right ?_ _)) legal pay covers
  rw [windowDemand,Finset.sup_le_iff]
  intro h hh
  let r := min h (36-j)
  have limit : j+1+9+r ≤ 46 := by unfold r; omega
  have raw := cells_bound f p (j+1) joined unseen r limit (gaps S)
    (fun _ hz => mem_Ico.mp (mem_filter.mp hz).1) K (known _ (by omega) limit)
  exact extended_price _ h r _ _ _ _ (min_le_left _ _) raw (fit h hh)

#print axioms window_choices
end Small
end
end Short2755.Primary.RootGame.Alias29.Contacts.Sieve
