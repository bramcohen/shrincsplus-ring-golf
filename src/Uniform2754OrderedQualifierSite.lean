import Uniform2754OrderedClip
import Uniform2754HighSourceRoot
import Uniform2754ChainRepairPhysicalPiece

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
open Contacts Finset Batch Paired Return.OrbitBill
open OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open PhysicalRanks
variable (k : Fin 3)

def pointRate (t : ℕ) : ℚ :=
  (((Event.width k * 2^t + 2048)/2049 : ℕ) : ℚ) / ((Event.width k * 2^t : ℕ) : ℚ)

theorem siteRate (t : ℕ) (hi : t ≤ 44) (s : Site) :
    probability (fun a : Ticket => (Event.path k a).site t = s) ≤ pointRate k t := by
  have d (x : Ticket) : (Event.path k x).site t = (routeOf k (draw k x).1).site t :=
    (drawSite k x t hi).symm
  have : Nonempty (Paths.Vector11 × Column × Event.Other k) :=
    Nonempty.map (fun z => (draw k z).2) (inferInstance : Nonempty Ticket)
  unfold probability
  rw [avgCongr (draw k),avgProd]
  simp only [d,Equiv.apply_symm_apply,avgConst]
  have hp := (Event.limits k).1
  have hpos : 0 < (Fintype.card (Core k) : ℚ) := by rw [coreSize]; positivity
  rw [avg]
  have iEq (x : Core k) : Masks.ind ((routeOf k x).site t = s) =
      if (routeOf k x).site t = s then (1:ℚ) else 0 := by unfold Masks.ind; split_ifs <;> rfl
  simp only [iEq]
  rw [←sum_filter,sum_const,nsmul_eq_mul,mul_one,pointRate,
    div_le_div_iff₀ hpos (by positivity),mul_comm _ (Fintype.card (Core k) : ℚ)]
  have u := rootCount k hi s
  unfold hits at u
  exact_mod_cast u

private theorem smallSite (a : Ticket) (t : ℕ) :
    ((Event.path k a).site t).val < Event.width k * 2^t := by
  induction t with
  | zero => rw [pow_zero,mul_one]; exact (Event.owner k a).isLt
  | succ t ih =>
    rw [Path.follows,pow_succ,← mul_assoc]
    unfold step
    exact lt_of_le_of_lt (Nat.mod_le _ _) (by
      cases (Event.path k a).dir t <;> simp <;> omega)

def contactAt (y : Ticket) (t : ℕ) (a : Ticket) :=
  let w := Event.path k y
  let p := Event.path k a
  p.site t = pairSite (w.site t) true false ∨
    p.site t = pairSite (w.site t) false false ∨
    p.site t = pairSite (w.site t) (w.dir (t-1)) true

theorem noEarly (a y : Ticket) (t : ℕ) (low : Event.width k * 2^t < 2048) :
    ¬ contactAt k y t a := by
  have small : Event.width k * 2^t ≤ 1024 := by
    rw [Event.width,show 16=(2:ℕ)^4 by decide,←pow_add,←pow_add] at low ⊢
    exact Nat.pow_le_pow_right (by decide : 0<2) (show 4+k.val+t≤10 by
      by_contra! h
      have z := Nat.pow_le_pow_right (by decide : 0<2) (show 11 ≤ 4+k.val+t by omega)
      omega)
  have ha := smallSite k a t
  have hy := smallSite k y t
  unfold contactAt
  dsimp only
  rcases t with _ | t
  · have h := (Event.limits k).2
    rw [pow_zero,mul_one] at ha hy
    cases (Event.path k y).dir (0-1) <;> simp [pairSite,Fin.ext_iff] <;> omega
  have prev := smallSite k y t
  rw [pow_succ,← mul_assoc] at small ha hy
  rw [Nat.add_sub_cancel,(Event.path k y).follows t]
  have drop (r : ℕ) (hr : r < 2049) : r % 2049 = r := Nat.mod_eq_of_lt hr
  cases h : (Event.path k y).dir t <;>
    simp only [pairSite,step,Fin.ext_iff,Bool.toNat_true,Bool.toNat_false] <;>
    simp (disch := omega) [drop] <;> omega

#print axioms siteRate
#print axioms noEarly

variable (y : Ticket)

private theorem either_bound {A : Type} [Fintype A] (P Q : A → Prop) :
    probability (fun a => P a ∨ Q a) ≤ probability P + probability Q := by
  unfold probability
  rw [← avgPlus]
  apply avgMono
  intro a
  by_cases p : P a <;> by_cases q : Q a <;> norm_num [Masks.ind,p,q]

def increment (t : ℕ) := if 2048 ≤ Event.width k * 2^t then pointRate k t else 0

theorem contact_rate (t : ℕ) (hi : t ≤ 44) :
    probability (contactAt k y t) ≤ 3 * increment k t := by
  unfold increment
  split
  · unfold contactAt
    dsimp only
    refine le_trans (either_bound _ _) ?_
    refine le_trans (add_le_add (siteRate k t hi _) (either_bound _ _)) ?_
    refine le_trans (add_le_add le_rfl (add_le_add (siteRate k t hi _) (siteRate k t hi _))) ?_
    exact le_of_eq (by ring)
  rename_i small
  have h (a : Ticket) := noEarly k a y t (lt_of_not_ge small)
  simp [probability,Masks.ind,h,avgConst]

def qualifierRate (d : ℕ) := pointRate k (d-12) + 3 * ∑ t ∈ Ico (d-12) d, increment k t

theorem qualifier_bound (d : ℕ) (hi : d ≤ 44) :
    probability (fun a => qualifiesAt k y a d) ≤ qualifierRate k d := by
  let w := Event.path k y
  let P := fun a : Ticket => (Event.path k a).site (d-12) = w.site (d-12)
  let Q := fun a => ∃ t ∈ Ico (d-12) d, contactAt k y t a
  refine le_trans (either_bound P Q) ?_
  unfold qualifierRate
  rw [mul_sum]
  refine add_le_add (siteRate k _ (by omega) _) ?_
  exact bucketUnion Q _ (contactAt k y) _ (fun _ h => h)
    (fun t ht => contact_rate k y t (by have := mem_Ico.mp ht; omega))

variable (n : ℕ)
def tooManyAt (d : ℕ) (b : Bucket n) :=
  29 ≤ (univ.filter fun i => qualifiesAt k y (b i) d).card

theorem tail_bound (d : ℕ) (hi : d ≤ 44) :
    probability (tooManyAt k y n d) ≤ (n.choose 29 : ℚ) * qualifierRate k d ^ 29 := by
  let P := fun a : Ticket => qualifiesAt k y a d
  let B := fun S : Finset (Fin n) => fun b : Bucket n => S ⊆ univ.filter fun i => P (b i)
  refine le_trans (bucketUnion _ (univ.powersetCard 29) B (fun _ => qualifierRate k d ^ 29) ?_ ?_) ?_
  · intro b h
    obtain ⟨S,hs,sz⟩ := exists_subset_card_eq (show 29 ≤ (univ.filter fun i => P (b i)).card from h)
    exact ⟨S,mem_powersetCard.mpr ⟨subset_univ _,sz⟩,hs⟩
  · intro S h
    have u := prescribed univ S (subset_univ S) (fun _ => P)
    change probability (B S) = (∏ _ ∈ S, probability P) at u
    rw [u,prod_const,(mem_powersetCard.mp h).2]
    exact pow_le_pow_left₀ (probNN _) (qualifier_bound k y d hi) _
  simp only [sum_const,nsmul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin,le_refl]

#print axioms qualifier_bound
#print axioms tail_bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
