import Uniform2754ChainThreeMarked
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option maxRecDepth 28000
set_option Elab.async false

open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
namespace Grant

variable {k : Fin 3} {n : ℕ} {j : Fin 44} {s : Fin 3}


namespace Project


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Coins.Account Coins.Account.CarrierEncode Paired


open Coins CarrierEvent CarrierEncode.OwnerCode



variable {d a : ℕ}


open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair.Hybrid
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix

open Coins.Density

theorem suffixCount {S : Finset Seed} {M : ℚ} (ha : a ≤ 44) (le : a ≤ d)
    (z : Density.Key a) (st : Coins.stable S) (sp : Sparse play blank S d M)
    (T : Finset Seed) (sub : T ⊆ Density.fiber S z) :
    (T.card : ℚ) * 4 * 2^(44-d) ≤ M := by
  let D := T ×ˢ (univ : Finset Coins.Pair)
  let F : Seed × Coins.Pair → Seed := fun p => rotate p.1 p.2
  have same (x y : Seed) (hx : x ∈ T) (hy : y ∈ T) (i : ℕ) (hi : i < 46-a) :
      x.2 ⟨i,by omega⟩ = y.2 ⟨i,by omega⟩ := by
    have eq := ((mem_filter.mp (sub hx)).2).trans ((mem_filter.mp (sub hy)).2).symm
    exact congrFun (congrArg Prod.snd eq) ⟨i,hi⟩
  have inj : Set.InjOn F D := by
    rintro ⟨x,b⟩ hx ⟨y,c⟩ hy e
    have ex := (mem_product.mp hx).1
    have ey := (mem_product.mp hy).1
    have bits : taps x.2 = taps y.2 := Prod.ext (same x y ex ey 1 (by omega))
      (same x y ex ey 0 (by omega))
    change rotate x b = rotate y c at e
    have exy : x = y := by rw [←Coins.twice x b,e,bits,Coins.twice]
    exact Prod.ext exy (congrArg (fun q : Seed => taps q.2) e)
  have h := sp (D.image F) (by
    intro x hx
    obtain ⟨⟨y,b⟩,hy,rfl⟩ := mem_image.mp hx
    exact st y (mem_filter.mp (sub (mem_product.mp hy).1)).1 b) (by
    intro x hx y hy
    obtain ⟨⟨u,b⟩,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨v,c⟩,hv,rfl⟩ := mem_image.mp hy
    refine ⟨rfl,?_⟩
    intro i lo hi
    change bitAt (swapEnds u.2 b) i = bitAt (swapEnds v.2 c) i
    rw [swapBit _ _ hi,swapBit _ _ hi]
    exact same u v (mem_product.mp hu).1 (mem_product.mp hv).1 (45-i) (by omega))
  rw [card_image_of_injOn inj,show D.card = T.card * 4 by
    rw [show D = T ×ˢ (univ : Finset Coins.Pair) from rfl,card_product,card_univ]
    norm_num [Coins.Pair],Nat.cast_mul,Nat.cast_ofNat] at h
  exact h


#print axioms suffixCount

def Journey.ratio (J : Journey d) (a : ℕ) :=
  if d ≤ a then J.mass * siteRate (a-d) / 2^46 else J.mass * 2^(d-a) / 2^46

theorem Journey.bounded (J : Journey d) (hd : d ≤ 44) (ha : a ≤ 44) (t : Directions) :
    Density.bounded a (J.support t) (J.ratio a) := by
  intro z
  unfold ratio
  split
  next le =>
    let y : Location := ⟨fun _ => z.1,fun _ _ => rfl⟩
    let K := J.visit le ha y
    have h := suffixCount ha le_rfl z (K.stable t) (K.sparse t)
      (Density.fiber (J.support t) z) (by
        intro x hx
        obtain ⟨m,e⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨memMeet.mpr ⟨m,congrArg Prod.fst e⟩,e⟩)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_right h (show (0:ℚ) ≤ 2^a by positivity))
    rw [mul_assoc _ _ (2^a),←pow_add,Nat.sub_add_cancel ha]
    ring_nf
    exact le_rfl
  next le =>
    have h := suffixCount ha (by omega) z (J.stable t) (J.sparse t)
      (Density.fiber (J.support t) z) (Subset.refl _)
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity),mul_assoc J.mass,←pow_add,
      Nat.sub_add_cancel (by omega : a ≤ d)]
    apply le_trans _ (mul_le_mul_of_nonneg_right h (show (0:ℚ) ≤ 2^d by positivity))
    rw [mul_assoc _ _ (2^d),←pow_add,Nat.sub_add_cancel hd]
    ring_nf
    exact le_rfl

#print axioms Journey.bounded

def Journey.unlit (J : Journey d) (hd : d ≤ 44) (ha : a ≤ 44) : Guide a where
  support := J.support
  hot := false
  account _ := .ordinary .fresh
  rate _ := J.ratio a
  stable := J.stable
  invariant := J.invariant
  ready _ := by intro U h;trivial
  state _ := rfl
  nonnegative t := by
    have h := sparseNonneg play (J.sparse t)
    unfold ratio siteRate
    split <;> positivity
  bound t _ := J.bounded hd ha t


def Journey.touch (J : Journey d) (hd : d ≤ 44) (ha : a ≤ 44) : Journey a where
  atEnd := targetAt a ha
  support := fun t => meetAt (J.support t) a (targetAt a ha) t
  mass := J.ratio a * 2^46
  stable t := meetStable ha (J.stable t) _ t
  invariant t b := by simp only [meetAt,J.invariant,Location.same]
  sparse t := (launch ha (J.support t) (J.ratio a) (J.stable t)
    ((J.unlit hd ha).nonnegative t) (J.bounded hd ha t) (targetAt a ha)).sparse t
  land _ _ h := (memMeet.mp h).2

def Journey.atCut (J : Journey d) (hd : d ≤ 44) (ha : a ≤ 44) (lit : Bool) : Guide a :=
  if lit then (J.touch hd ha).centered (fun _ => rfl) else J.unlit hd ha

theorem Journey.cutHot (J : Journey d) (hd : d ≤ 44) (ha : a ≤ 44) (lit : Bool) :
    (J.atCut hd ha lit).hot = lit := by cases lit <;> rfl

theorem Journey.cutMem (J : Journey d) (hd : d ≤ 44) (ha : a ≤ 44)
    {t : Directions} {x : Seed} (h : x ∈ J.support t) :
    x ∈ (J.atCut hd ha (Account.live (play x) (goal 0 t) a)).support t := by
  unfold atCut
  split
  next e =>
    rw [Account.live,Reentry.sameCenter,Nat.add_zero] at e
    exact memMeet.mpr ⟨h,e⟩
  exact h

#print axioms Journey.atCut
#print axioms Journey.cutMem

end Project

end Grant
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Three
