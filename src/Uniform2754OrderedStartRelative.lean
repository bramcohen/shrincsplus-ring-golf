import Uniform2754OrderedStartFamily
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
set_option Elab.async false

namespace Forest.Physical.Start
open Coins Coins.Account Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths Coins.Account.CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open HighSource.Return.OrbitBill

open _root_.Short2755.Primary.RootGame.Alias29 (Site)

open _root_.Uniform2754.OrderedStart.Pivot (prior depth seenExposure bounded)

namespace Seeds

variable {k : Fin 3} {d s : ℕ} {P : Ticket → Prop} {T : Finset Seed}


variable {B : ℕ} {y : Site}


variable {n j : ℕ} {b : Bucket n} {x : Ticket} {vs : Fin n → Role}


attribute [local irreducible] family
open _root_.Uniform2754.OrderedStart.Pivot (siteMass relativeHistory)

def mass (s : ℕ) (P : Ticket → Prop) : ℚ :=
  ((_root_.Uniform2754.OrderedStart.Pivot.pool P).card : ℚ) / 2^(46-s)

theorem massNN (s : ℕ) (P : Ticket → Prop) : 0 ≤ Seeds.mass s P :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- Keep the site distribution intact while fixing the remaining bits. -/
theorem perKey (hi : s ≤ 46) (h : Exposed k s P)
    (rep : ∀ r ∈ T, represented k B s y P r) (z : Site) (a : Fin (46-s) → Bool) :
    ((Density.fiber T (AnyCut.normal y B s z,a)).card : ℚ) ≤
      Seeds.mass s P * siteMass k P s z := by
  let A := _root_.Uniform2754.OrderedStart.Pivot.pool P
  let V := A.filter fun x => (Event.path k x).site s = z
  have cnt : ((Density.fiber T (AnyCut.normal y B s z,a)).card : ℚ) ≤
      (V.card : ℚ) / 2^(46-s) := by
    rw [le_div_iff₀ (by positivity)]
    have c := inject (T:=T) hi h (AnyCut.normal y B s z,a) z (by
      intro r hr
      obtain ⟨u,v⟩ := mem_filter.mp hr
      obtain ⟨x,hx,tape,site⟩ := rep r u
      exact ⟨x,hx,tape,(normalEq y B s _ _).mp (site.symm.trans (congrArg Prod.fst v))⟩)
    exact_mod_cast c
  refine cnt.trans_eq ?_
  change (V.card : ℚ) / 2^(46-s) = ((A.card:ℚ)/2^(46-s)) * ((V.card:ℚ)/A.card)
  by_cases e : A.card = 0
  · have q : V.card = 0 := Nat.eq_zero_of_le_zero ((card_le_card (filter_subset _ _)).trans_eq e)
    rw [q,Nat.cast_zero,zero_div,zero_div,mul_zero]
  have nz : (A.card:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr e
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ nz]

def jointCount (s : ℕ) (U : Finset Seed) (S : Fin n → Finset Seed)
    (R : Finset (Fin n)) (a : Fin (46-s) → Bool)
    (c : Fin n → Fin (46-s) → Bool) (δ : Fin n → Site) :=
  ∑ z : Site, ((Density.fiber U (z,a)).card : ℚ) *
    ∏ i ∈ R, ((Density.fiber (S i) (z + δ i,c i)).card : ℚ)

theorem relativeCount {xs : List (Cover.Mark (Fin n))} {f : FrameOf} {p : Tapes (Fin n)}
    {U : Finset Seed} {S : Fin n → Finset Seed} {H : Fin n → Ticket → Prop}
    (w : Contacts.Path) (e : Cover.Complete f p (j+1) 11 xs)
    (hj : j < 26) (lo : j+1+10 ≤ s) (hi : s ≤ 46)
    (target : Exposed k (j+1) P) (past : ∀ i, Exposed k (j+1) (H i))
    (reprU : ∀ r ∈ U, represented k (j+1) s y P r)
    (reprS : ∀ i, ∀ r ∈ S i, represented k (j+1) s y
      (_root_.Uniform2754.OrderedStart.Pivot.prior k j w xs H i) r)
    (R : Finset (Fin n)) (a : Fin (46-s) → Bool)
    (c : Fin n → Fin (46-s) → Bool) (δ : Fin n → Site) :
    jointCount s U S R a c δ ≤
      (Seeds.mass s P * ∏ i ∈ R,
        Seeds.mass s (_root_.Uniform2754.OrderedStart.Pivot.prior k j w xs H i)) *
        (_root_.Uniform2754.OrderedStart.Pivot.base (s-(j+1)) ^ R.card *
        _root_.Uniform2754.OrderedStart.Pivot.factor (fun i => _root_.Uniform2754.OrderedStart.Pivot.excess (s-(j+1)) (_root_.Uniform2754.OrderedStart.Pivot.depth xs i)) R) := by
  let σ := Equiv.ofBijective (AnyCut.normal y (j+1) s)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h => (normalEq y (j+1) s a b).mp h,rfl⟩)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (relativeHistory e hj lo hi target past w R δ)
    (mul_nonneg (massNN _ _) (prod_nonneg fun _ _ => massNN _ _)))
  unfold jointCount
  rw [←Equiv.sum_comp σ,mul_sum]
  apply sum_le_sum
  intro z _
  rw [mul_mul_mul_comm (Seeds.mass s P),←prod_mul_distrib]
  apply mul_le_mul (perKey hi (target.later (by omega)) reprU z a) _
    (prod_nonneg fun _ _ => Nat.cast_nonneg _)
    (mul_nonneg (massNN _ _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
  apply prod_le_prod (fun _ _ => Nat.cast_nonneg _)
  intro i _
  have seen := _root_.Uniform2754.OrderedStart.Pivot.seenExposure e hj k w i
  have hlim := _root_.Uniform2754.OrderedStart.Pivot.bounded e i
  have m := perKey hi (((past i).later (by omega)).both (seen.later (by omega)))
    (reprS i) (z + δ i) (c i)
  rw [translate] at m
  exact m

#print axioms Seeds.relativeCount
end Seeds
end Forest.Physical.Start
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
