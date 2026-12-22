import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Uniform2754ChainRepairGapClipGrow
import Uniform2754OrderedGapHistogram

-- Uniform2754OrderedGapFactors
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Arrival
open Polynomial Finset
open Contacts Paths Batch
noncomputable section
set_option maxHeartbeats 2800000

/-- Adding a polynomial over the naturals can only increase each coefficient. -/
def Under (P Q : Polynomial ℕ) := ∃ T, Q = P + T

namespace Under
variable {P Q R S : Polynomial ℕ}

theorem refl (P : Polynomial ℕ) : Under P P := ⟨0,by simp⟩

theorem trans (a : Under P Q) (b : Under Q R) : Under P R := by
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,rfl⟩ := b
  exact ⟨x+y,add_assoc ..⟩

theorem mul (a : Under P Q) (b : Under R S) : Under (P*R) (Q*S) := by
  obtain ⟨x,rfl⟩ := a
  obtain ⟨y,rfl⟩ := b
  exact ⟨x*R+P*y+x*y,by ring⟩

theorem pow (a : Under P Q) (n : ℕ) : Under (P^n) (Q^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact refl _
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul a

theorem coeff_le (a : Under P Q) (r : ℕ) : P.coeff r ≤ Q.coeff r := by
  obtain ⟨x,rfl⟩ := a
  rw [coeff_add]
  omega

theorem promote (a : Under P Q) {d e n : ℕ} (de : d ≤ e) (en : e ≤ n) :
    Under (P^(n-d)*Q^d) (P^(n-e)*Q^e) := by
  have he : n-d = (n-e)+(e-d) := by omega
  rw [he,pow_add,show Q^e = Q^(e-d)*Q^d by rw [←pow_add,Nat.sub_add_cancel de]]
  rw [←mul_assoc]
  exact ((refl _).mul (a.pow _)).mul (refl _)

end Under

def tile (n a b : ℕ) : Polynomial ℕ :=
  1 + C a * Polynomial.X + C b * Polynomial.X^(n+1)

theorem tile_mono {a b a' b' : ℕ} (n : ℕ) (ha : a ≤ a') (hb : b ≤ b') :
    Under (tile n a b) (tile n a' b') := by
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨y,rfl⟩ := Nat.exists_eq_add_of_le hb
  refine ⟨C x * Polynomial.X + C y * Polynomial.X^(n+1),?_⟩
  simp only [tile,map_add]
  ring

def light (n h : ℕ) := tile n 0 h
def pair (n h : ℕ) := tile n h h
def boost (n h : ℕ) := pair n (4*h)
def mark (n h : ℕ) := tile n (4*h) h

theorem early (n h : ℕ) {y i a : ℕ} (hi : i ≤ a) (ha : a ≤ y) :
    Under (light n h ^ (y-i)*boost n h ^ i) (light n h ^ (y-a)*boost n h ^ a) :=
  Under.promote (tile_mono n (by omega : 0 ≤ 4*h) (by omega : h ≤ 4*h)) hi ha

theorem late (n h f : ℕ) {d z j b L : ℕ} (hf : f ≤ h) (hd : d ≤ z)
    (hj : j ≤ d) (hb : j ≤ b) (bz : b ≤ z) (sz : z ≤ L) :
    Under (pair n h ^ (d-j)*mark n h ^ j * pair n f ^ (L-d))
        (pair n h ^ (z-b)*boost n h ^ b * pair n f ^ (L-z)) := by
  have inc : Under (mark n h) (boost n h) := tile_mono n le_rfl (by omega)
  have base : Under (pair n f) (pair n h) := tile_mono n hf hf
  have top : Under (pair n h) (boost n h) := tile_mono n (by omega) (by omega)
  rw [show L-d = (z-d)+(L-z) by omega,pow_add,←mul_assoc]
  refine Under.mul ?_ (Under.refl _)
  refine (Under.mul ((Under.refl _).mul (inc.pow j)) (base.pow (z-d))).trans ?_
  rw [mul_right_comm,←pow_add,show d-j+(z-d)=z-j by omega]
  exact Under.promote top hb bz

#print axioms early
#print axioms late
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Arrival

-- Uniform2754OrderedGapRaw
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Arrival
open Polynomial Finset Contacts Paths Batch _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {n u b : ℕ} {g : Fin n → Status}

def raw (n : ℕ) (ρ : Fin n → Bool → ℕ) :=
  ∏ j, tile n (ρ j false) (ρ j true)

theorem raw_sum (ρ : Fin n → Bool → ℕ) :
    raw n ρ = ∑ p : Pick (Fin n), C (ticks ρ p) * Polynomial.X ^ address n p := by
  symm
  unfold address ticks raw
  simp_rw [pow_add,pow_mul,←powers (Polynomial.X : Polynomial ℕ) (Polynomial.X^(n+1)),
    map_prod,←prod_mul_distrib]
  rw [←Fintype.prod_sum (fun j d => C (multipliers ρ j d) *
    token (Polynomial.X : Polynomial ℕ) (Polynomial.X^(n+1)) d)]
  apply prod_congr rfl
  intro j _
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp [token,multipliers,tile]
  ring

theorem raw_coeff (ρ : Fin n → Bool → ℕ) (m : ℕ) :
    (raw n ρ).coeff m = atDegree (ticks ρ) (address n) m := by
  rw [raw_sum,finsetSum_coeff,atDegree,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [coeff_C_mul_X_pow]
  by_cases h : address n p = m
  · simp [h]
  simp [h,Ne.symm h]

def charge (n D : ℕ) (P : Polynomial ℕ) (A : ℕ → ℕ → ℚ) :=
  ∑ m ∈ range ((n+1)^2), let a := m%(n+1); let t := m/(n+1)
    (P.coeff m : ℚ) / (D:ℚ)^(a+t) * A a t

theorem charge_mono {P Q : Polynomial ℕ} (h : Under P Q)
    (D n : ℕ) (A : ℕ → ℕ → ℚ) (nn : ∀ a t, 0 ≤ A a t) :
    charge n D P A ≤ charge n D Q A := by
  refine sum_le_sum fun m _ => ?_
  dsimp only
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (h.coeff_le m)) (by positivity)) (nn _ _)

theorem packed_eq (h : Limit4 b g) (u : ℕ) (A : ℕ → ℕ → ℚ) :
    packed u b n (summary b g) A = charge n (den u b) (raw n (labelRate u b g)) A := by
  unfold packed
  dsimp only
  let R := ink u b 1 1 (summary b g)+1
  have head : (∏ j,(1+labelRate u b g j false+labelRate u b g j true)) < R := by
    have eq := paletteEq (u:=u) h 1 1
    simp only [mul_one] at eq
    exact lt_of_eq_of_lt eq (Nat.lt_succ_self _)
  rw [←paletteEq (u:=u) h R (R^(n+1))]
  change row n R (code (labelRate u b g) n R) (den u b) A = _
  refine sum_congr rfl fun m hm => ?_
  dsimp only
  rw [raw_coeff,getCode _ _ _ (Fintype.card_fin n).le head m (mem_range.mp hm)]

#print axioms packed_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Arrival

-- Uniform2754OrderedGapContract
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Arrival
open Polynomial Finset Contacts Paths Batch
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
variable {n u b : ℕ} {g : Fin n → Status} {w : Paired.Window}

def factor (n u b a t : ℕ) := tile n (rgb u b a t false) (rgb u b a t true)

def factors (u b : ℕ) (g : Fin n → Status) (e : ℕ) :=
  factor n u b e 1 ^ ((atAge b g e).card-(star b g e).card) *
    factor n u b e 4 ^ (star b g e).card

private theorem group_eq (h : Limit4 b g) (e : ℕ) :
    (∏ j∈atAge b g e,factor n u b (ageAt b (g j)) (badge (g j))) =
      factors u b g e := by
  unfold factors
  let A := atAge b g e
  let T := star b g e
  have sub : T ⊆ A := filter_subset ..
  rw [←prod_sdiff sub,←card_sdiff_of_subset sub]
  congr 1
  · refine (prod_congr rfl ?_).trans (prod_const (b:=factor n u b e 1))
    intro j m
    obtain ⟨p,y⟩ := mem_sdiff.mp m
    have q : badge (g j) ≠ 4 := fun he => y (mem_filter.mpr ⟨p,he⟩)
    have v := h.2 j
    have l := (legalAge (h.1.1 j)).2
    rw [(mem_filter.mp p).2,show badge (g j)=1 by omega]
  refine (prod_congr rfl ?_).trans (prod_const (b:=factor n u b e 4))
  intro j m
  obtain ⟨p,y⟩ := mem_filter.mp m
  rw [(mem_filter.mp p).2,y]

def unit (u b : ℕ) := 2 * (den u b / 4096)

def arrival (n u b : ℕ) (s : Summary) :=
  let h := unit u b
  light n h ^ (s.pop 2-s.badges 2) * boost n h ^ s.badges 2 *
    (pair n h ^ (s.pop 3-s.badges 3) * mark n h ^ s.badges 3 * pair n (num u b) ^ s.pop 4)

theorem raw_eq (h : Limit4 b g) (u : ℕ) :
    raw n (labelRate u b g) = arrival n u b (summary b g) := by
  have eq : raw n (labelRate u b g) = ∏ a ∈ range 5, factors u b g a := by
    unfold raw labelRate
    rw [←prod_fiberwise_of_maps_to (fun j _ => ageBound j g b :
      ∀ j∈univ,ageAt b (g j)∈range 5)]
    exact prod_congr rfl fun a _ => group_eq h a
  have last : factors u b g 4 = pair n (num u b) ^ (atAge b g 4).card := by
    have sub : star b g 4 ⊆ atAge b g 4 := filter_subset ..
    simp only [factors,factor,rgb,if_true,pair,←pow_add,
      Nat.sub_add_cancel (card_le_card sub)]
  rw [eq,prod_range_succ,last]
  have scale : 8 * (den u b / 4096) = 4 * unit u b := by unfold unit; ring
  norm_num [prod_range_succ,factors,factor,arrival,light,boost,pair,mark,
    summary,rgb,rateUnit,Paired.enter,scale,show 2 * (den u b / 4096) = unit u b from rfl,tile]
  ring

def bit (x : ℕ) := if x = 0 then 0 else 1

def contract (n u b : ℕ) (w : Paired.Window) :=
  let h := unit u b
  light n h ^ (w.y-bit w.ty) * boost n h ^ bit w.ty *
    (pair n h ^ (w.z-bit w.tz) * boost n h ^ bit w.tz * pair n (num u b) ^ (n-w.k-w.x-w.y-w.z))

theorem arrival_under {s : Summary} (fit : FitsSummary n w s) (hu : Width u) (hb : b < 11) :
    Under (arrival n u b s) (contract n u b w) := by
  have small : num u b ≤ unit u b := by
    have valid := validUnit hu hb
    have z := flatTop hu hb
    rw [startRate,div_le_div_iff₀ (by exact_mod_cast valid.1) (by norm_num)] at z
    have e : num u b * 2048 ≤ 1 * den u b := by exact_mod_cast z
    have := Nat.mul_div_cancel' valid.2
    unfold unit
    omega
  have bound (a t : ℕ) (ha : a < 4) (z : t=0 → s.badges a=0) :
      s.badges a ≤ bit t := by
    unfold bit
    split
    · exact (z ‹_›).le
    exact fit.maxStar a ha
  have on (a t : ℕ) (h : badgeFits a t) : bit t ≤ a := by
    unfold bit badgeFits at *
    split <;> omega
  have total := fit.all
  simp only [sum_range_succ,sum_range_zero,zero_add,fit.k,fit.x,fit.y] at total
  have size := fit.size
  have d := fit.z
  unfold arrival contract
  dsimp only
  rw [fit.y, show s.pop 4 = (n-w.k-w.x-w.y)-s.pop 3 by omega]
  exact Under.mul (early _ _ (bound 2 _ (by decide) fit.ty) (on _ _ fit.capY))
    (late _ _ _ small fit.z (fit.le 3) (bound 3 _ (by decide) fit.tz) (on _ _ fit.capZ)
      (by omega))

#print axioms raw_eq
#print axioms arrival_under
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Arrival

-- Uniform2754OrderedGapBasis
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Arrival
open Polynomial Finset Contacts Paths Batch _root_.Alias29.Radix
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
variable {n u b : ℕ} {g : Fin n → Status}


variable (n D : ℕ) (A : ℕ → ℕ → ℚ)

theorem charge_sum {ι : Type} (s : Finset ι) (f : ι → Polynomial ℕ) :
    charge n D (∑ i ∈ s, f i) A = ∑ i ∈ s, charge n D (f i) A := by
  unfold charge
  simp only [finsetSum_coeff,Nat.cast_sum,sum_div,sum_mul]
  rw [sum_comm]

theorem charge_single (v a b : ℕ) (ha : a ≤ n) (hb : b ≤ n) :
    charge n D (C v * Polynomial.X^(a+(n+1)*b)) A =
      (v:ℚ) / (D:ℚ)^(a+b) * A a b := by
  have hm : a+(n+1)*b < (n+1)^2 := by nlinarith
  unfold charge
  rw [sum_eq_single_of_mem _ (mem_range.mpr hm)]
  · simp [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_succ_of_le ha),
      Nat.add_mul_div_left _ _ (Nat.succ_pos n),Nat.div_eq_of_lt (Nat.lt_succ_of_le ha)]
  intro m _ h
  simp [h]

def arc (n : ℕ) : Polynomial ℕ := Polynomial.X + Polynomial.X^(n+1)
def transformed (A : ℕ → ℕ → ℚ) (p t : ℕ) :=
  ∑ a ∈ range (p+1), (p.choose a:ℚ) * A a (p-a+t)

theorem charge_arc (v p t : ℕ) (h : p+t ≤ n) :
    charge n D (C v * arc n ^ p * (Polynomial.X^(n+1))^t) A =
      (v:ℚ) / (D:ℚ)^(p+t) * transformed A p t := by
  unfold arc transformed
  rw [add_pow,mul_sum,sum_mul,charge_sum,mul_sum]
  refine sum_congr rfl fun a m => ?_
  have ha := mem_range.mp m
  have eq : C v * (Polynomial.X ^ a * (Polynomial.X ^ (n+1))^(p-a) *
      (p.choose a : Polynomial ℕ)) * (Polynomial.X^(n+1))^t =
      C (v*p.choose a) * (Polynomial.X : Polynomial ℕ)^(a+(n+1)*(p-a+t)) := by
    rw [map_mul,pow_add _ a,pow_mul _ (n+1),pow_add _ (p-a),show C (p.choose a) = (p.choose a : Polynomial ℕ) from map_natCast (C : ℕ →+* Polynomial ℕ) (p.choose a)]
    ring
  rw [eq,charge_single n D A _ _ _ (by omega) (by omega),
    show a+(p-a+t)=p+t by omega,Nat.cast_mul]
  ring

#print axioms charge_arc
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Arrival

-- Uniform2754OrderedGapDot
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Arrival
open Polynomial Finset Contacts Paths Batch
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 2600000
variable {n u b : ℕ} {w : Paired.Window}

def line (h : ℕ) : Polynomial ℕ := 1 + C h * Polynomial.X

def dotCost (D d e : ℕ) (P T : Polynomial ℕ) (A : ℕ → ℕ → ℚ) :=
  ∑ p ∈ range (d+1), ∑ t ∈ range (e+1),
    ((P.coeff p:ℚ) * (T.coeff t:ℚ)) / (D:ℚ)^(p+t) * transformed A p t

theorem charge_dot (D d e : ℕ) (P T : Polynomial ℕ) (A : ℕ → ℕ → ℚ)
    (hp : P.natDegree ≤ d) (ht : T.natDegree ≤ e) (h : d+e ≤ n) :
    charge n D (P.comp (arc n) * T.comp (Polynomial.X^(n+1))) A = dotCost D d e P T A := by
  unfold dotCost comp
  rw [eval₂_eq_sum_range' C (Nat.lt_succ_of_le hp),
      eval₂_eq_sum_range' C (Nat.lt_succ_of_le ht),sum_mul,charge_sum]
  refine sum_congr rfl fun p m => ?_
  rw [mul_sum,charge_sum]
  refine sum_congr rfl fun t l => ?_
  have mp := mem_range.mp m
  have mt := mem_range.mp l
  rw [show C (P.coeff p) * arc n ^ p * (C (T.coeff t) * (Polynomial.X ^ (n+1))^t) =
      C (P.coeff p*T.coeff t) * arc n ^ p * (Polynomial.X ^ (n+1))^t by rw [map_mul]; ring,
    charge_arc n D A _ _ _ (by omega),Nat.cast_mul]

theorem line_bound (h k : ℕ) : (line h ^ k).natDegree ≤ k := by
  have one : (line h).natDegree ≤ 1 := by
    unfold line
    exact (natDegree_add_le ..).trans (max_le (by simp)
      ((natDegree_C_mul_le ..).trans (by simp)))
  exact natDegree_pow_le.trans ((Nat.mul_le_mul_left k one).trans (by simp))

def top (n u b : ℕ) (w : Paired.Window) :=
  let h := unit u b
  line (4*h) ^ (bit w.ty+bit w.tz) * line h ^ (w.z-bit w.tz) *
    line (num u b) ^ (n-w.k-w.x-w.y-w.z)

theorem contract_dot {s : Summary} (fit : FitsSummary n w s) (u b : ℕ) (A : ℕ → ℕ → ℚ) :
    charge n (den u b) (contract n u b w) A =
      dotCost (den u b) (n-w.k-w.x-(w.y-bit w.ty)) (w.y-bit w.ty) (top n u b w)
        (line (unit u b) ^ (w.y-bit w.ty)) A := by
  have on (a t : ℕ) (h : badgeFits a t) : bit t ≤ a := by
    unfold bit badgeFits at *
    split <;> omega
  have hy := on _ _ fit.capY
  have hz := on _ _ fit.capZ
  have size := fit.size
  rw [←charge_dot (n:=n) _ _ _ _ _ _ ?_ (line_bound ..) (by omega)]
  · have l (h : ℕ) : (line h).comp (arc n) = pair n h := by
      simp [line,add_comp,mul_comp,arc,pair,tile]
      ring
    have r (h : ℕ) : (line h).comp (Polynomial.X^(n+1)) = light n h := by
      simp [line,add_comp,mul_comp,light,tile]
    simp only [top,contract,boost,mul_comp,pow_comp,l,r]
    rw [pow_add _ (bit w.ty)]
    congr 1
    ring
  unfold top
  dsimp only
  exact natDegree_mul_le.trans ((Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add (line_bound ..) (line_bound ..)))
    (line_bound ..)).trans (by omega))

#print axioms contract_dot
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Arrival

-- Uniform2754OrderedGapContractWord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 18000
variable {n u b : ℕ} {g : Fin n → Status} {w : Window}

open Arrival

def contractCost (n u b : ℕ) (w : Paired.Window) :=
  dotCost (den u b) (n-w.k-w.x-(w.y-bit w.ty)) (w.y-bit w.ty) (Arrival.top n u b w)
    (line (unit u b) ^ (w.y-bit w.ty))

theorem cover_contract (hu : Width u) (hb : b < 11) (h : Describes b g w)
    {A : ℕ → ℕ → ℚ} {cut : ℕ} {L : ℕ → ℚ} (pos : ∀ a, 0 ≤ L a) :
    packed u b n (summary b g) (localClip n w cut A L) ≤
      contractCost n u b w (localClip n w cut A L) := by
  unfold contractCost
  rw [←contract_dot (FitsSummary.ofDesc h),packed_eq h.reach,raw_eq h.reach]
  apply charge_mono (arrival_under (FitsSummary.ofDesc h) hu hb)
  intro x y
  unfold localClip clipped
  split_ifs
  · exact le_rfl
  · exact le_max_left ..
  exact mul_nonneg (by positivity) (pos _)

/-- Keep a separate allowance for each upper bound on the number of recent
labels. A state may either use the full growth bound or expand a prefix
of its possible arrival degrees. -/
structure ContractEstimate (n u : ℕ) (b : Fin 11) (c : ℕ) (V : Summary → ℕ → ℚ)
    (Q : ℕ → Scalar) (L : ℕ → ℕ → ℚ) : Prop where
  pos : ∀ a t, 0 ≤ L a t
  mono : ∀ a, Monotone (L a)
  nn : ∀ s r, 0 ≤ V s r
  out : ∀ s w, FitsSummary n w s → ∀ r, V s r ≤ L b.val (min n (r+w.x+w.y+w.z))
  cap : ∀ a, a < b.val → ∀ i j w,
    0 ≤ Q (a+1) i j w ∧ Q (a+1) i j w ≤ L a (min n (recentCount w))
  last : ∀ i j w s, FitsSummary n w s → ∃ cut : ℕ,
    contractCost n u b.val w (localClip n w cut
      (shortCell u n b c (s.pop 0) i (V s)) (L b.val)) ≤ Q b.val i j w ∨
      growth n (L b.val) (recentCount w) ≤ Q b.val i j w
  next : ∀ a, a < b.val → ∀ i j w s, FitsSummary n w s → ∃ cut : ℕ,
    contractCost n u a w (localClip n w cut
      (fun x y => avg (fun r => wholeRow u a n w i j (Q (a+1)) r (counts x y))) (L a)) ≤ Q a i j w ∨
      growth n (L a) (recentCount w) ≤ Q a i j w

theorem ContractEstimate.toWord {b : Fin 11} {c : ℕ} {V : Summary → ℕ → ℚ} {Q : ℕ → Scalar}
    {L : ℕ → ℕ → ℚ} (h : ContractEstimate n u b c V Q L) (hu : Width u) (hi : n≤73) (hc : c<4) :
    WordCheck (n:=n) u b c (fun g => V (summary b.val g)) Q := by
  constructor
  · intro i j g w t
    obtain ⟨cut,payment|payment⟩ := h.last i j w _ (FitsSummary.ofDesc t)
    · unfold compressed
      have linear {A B : Type} [Fintype A] [Fintype B] (W : B → ℚ) (X : A → B → ℚ) :
          avg (fun a => ∑ r,W r*X a r) = ∑ r,W r * avg (fun a => X a r) := by
        unfold avg
        rw [sum_comm,sum_div]
        exact sum_congr rfl fun _ _ => by rw [←mul_sum,mul_div_assoc]
      rw [linear]
      refine cover_local hu b.isLt t _ ?_ (L b.val) (h.pos _) ?_ ((cover_contract hu b.isLt t (h.pos _)).trans payment)
      · intro p; rw [shortCell,countsLoad]; rfl
      intro p m
      have e := final_charge b hc hi m t i V (L b.val) h.nn h.out
      rw [shortCell,countsLoad] at e
      exact e
    exact (final_growth hu b hc hi t i V (L b.val) (h.pos _) h.nn h.out).trans payment
  intro a ha i j g w t
  have nn := fun i j w => (h.cap a ha i j w).1
  have le := fun i j w => (h.cap a ha i j w).2
  obtain ⟨cut,payment|payment⟩ := h.next a ha i j w _ (FitsSummary.ofDesc t)
  · refine cover_local hu (ha.trans b.isLt) t _ ?_ (L a) (h.pos _) ?_ ((cover_contract hu (ha.trans b.isLt) t (h.pos _)).trans payment)
    · intro p; rw [countsLoad]
    exact fun _ m => step_charge hi m t i j _ _ (h.mono a) (h.pos _) nn le
  exact (step_growth hu (ha.trans b.isLt) hi t i j _ _ (h.mono a) (h.pos _) nn le).trans payment

#print axioms ContractEstimate.toWord
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
