import Uniform2752InteriorJointEarlyUnique
import Uniform2752InteriorJointMiddleSlot

/-! JointOrdinarySel2752 (InteriorJointFourClosure2752 §3.3 step 12.A, M5).
Selection at an ordinary middle slot when the layout charges each marker
product at most the ordinary coefficient of its shape, in particular when it
charges the early coefficient of its keys (M4). The layout's monomials do
not depend on its coefficients, so raising the marker coefficients to the
ordinary ones only raises the selection sum, and `priced_sel` applies to the
raised layout.

Hypotheses of `middleSel` and what discharges them:
* `h`, `pos`, `mt`, `rate`, `unit`, `cost`, `alpha`, `scale`, `wcap`: the same
  rate-certificate facts `middleSlot` takes; no layout content.
* `first`, `post`, `late`: the slot range `I.j < t ≤ 35` and `L.first = I.j`.
* `distinct`, `hd`, `ho`, `d`, `o`: the layout has one direct site `D` and one
  outer site `O` at `t`, outside the marker pool `S` (definition of `atSite`).
* `k`, `validAt`, `inj`: the marker sites of `t` carry distinct valid grid keys
  (definition of `atSite` on marker requests).
* `check`: `Words.complete B q c = true`, a kernel table check.
* `fam`: `L.markers t = family k S (polynomial B q c)` (definition of `markers`).
* `early`: `L.coeff t A = earlyCoeff B q c (A.image k)` on markers
  (definition of `coeff`, as in the physical slot bill of JointOccupied).
* `qpos`, `sites`, `cd`, `co`: the site prices are nonnegative and capped by the
  slot's window sites; `cd`, `co` also need coefficient one on `{D}`, `{O}`
  (definition of `coeff` on singletons).
* `ad`, `ao`, `am`: donors are at least the certified slot vector over `K.alpha`
  (definition of `donor`).
The concrete layout is not on 40a0e93077; these name the fields it must fix. -/
namespace Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
open Finset Uniform2752InteriorBandRates Sieve.Later Sieve.Columns.Fanout
open Uniform2752InteriorBandTariff (tariff polynomial)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {ι : Type} [Fintype ι]

/-- The layout `L` with the coefficients of the marker products at slot `t`
replaced by `c`. -/
def raise (L : Layout ι) (t : Slot) (c : Finset ι → ℚ) (c0 : ∀ m, 0 ≤ c m) : Layout ι where
  atSite := L.atSite
  first := L.first
  markers := L.markers
  coeff t' m := if t' = t ∧ m ∈ L.markers t then c m else L.coeff t' m
  donor := L.donor
  coeff0 t' m := by
    split
    · exact c0 m
    · exact L.coeff0 t' m
  donor0 := L.donor0

theorem raiseMon (L : Layout ι) (t : Slot) (c : Finset ι → ℚ) (c0 : ∀ m, 0 ≤ c m) (t' : Slot) :
    (L.raise t c c0).model.Mon t' = L.model.Mon t' := rfl

/-- Selection with marker coefficients bounded by the ordinary coefficients. -/
theorem pricedSelLe (L : Layout ι) {t : Slot} (diff : t ≠ L.first)
    {D O : ι} {S : Finset ι} (distinct : D ≠ O) (hd : D ∉ S) (ho : O ∉ S)
    (d : ∀ x, (L.atSite x).role = .direct t → x = D)
    (o : ∀ x, (L.atSite x).role = .outer t → x = O)
    (k : ι → Key) (validAt : ∀ x ∈ S, Grid.valid (k x)) (inj : Set.InjOn k S)
    (K : Uniform2752InteriorBandTariff.Consts) (R : Transform.Rates) (m : Transform.Matched K R) (q c : ℕ)
    (check : Words.complete K q c = true)
    (fam : L.markers t = family k S (polynomial K q c))
    (le : ∀ A ∈ L.markers t, L.coeff t A ≤
      Sieve.Later.coeff K.weight (polynomial K q c) (shape k A))
    (P : ι → ℚ) (pos : ∀ x, 0 ≤ P x)
    (y : List ℕ) (len : y.length = 10) (cap : ∀ i, (y.drop 2).getD i 0 ≤ R.unit)
    (h : 0 < Fees.numerator R (tariff K q c) y)
    (cd : L.cost t P {D} ≤ (y.getD 0 0 : ℚ) / R.unit)
    (co : L.cost t P {O} ≤ (y.getD 1 0 : ℚ) / R.unit)
    (pay : ∀ x ∈ S, P x / 2048 ≤ Fees.price K.unit (y.drop 2) (kind (k x)))
    (ad : Fees.alpha R (tariff K q c) y 0 ≤ L.donor D)
    (ao : Fees.alpha R (tariff K q c) y 1 ≤ L.donor O)
    (am : ∀ x ∈ S, Fees.alpha R (tariff K q c) y (2+(kind (k x)).val) ≤ L.donor x)
    (J : Finset ι) :
    ∑ A ∈ (L.model.Mon t).filter (fun A => J ⊆ A), L.coeff t A * ∏ s ∈ A, P s / 2048 ≤
      Fees.H R (tariff K q c) y * ∏ x ∈ J, L.donor x := by
  let cf := fun A => Sieve.Later.coeff K.weight (polynomial K q c) (shape k A)
  let L' := L.raise t cf (fun _ => Sieve.Later.coeff_nonneg _ _ _)
  have single (x : ι) (hx : x ∉ S) : L'.cost t P {x} = L.cost t P {x} := by
    have out : {x} ∉ L.markers t := by
      rw [fam]
      intro mem
      exact hx ((mem_powerset.mp (mem_filter.mp mem).1) (mem_singleton_self x))
    simp only [cost, L', raise, out, and_false, if_false]
  have main := L'.priced_sel (t := t) diff distinct hd ho d o k validAt inj K R m q c check
    fam (fun A hA => (if_pos ⟨rfl, hA⟩ : (if t = t ∧ A ∈ L.markers t then cf A else L.coeff t A) = cf A))
    P pos y len cap h
    (by rw [single D hd]; exact cd) (by rw [single O ho]; exact co) pay ad ao am J
  refine le_trans (sum_le_sum fun A _ => ?_) main
  refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun x _ => div_nonneg (pos x) (by norm_num))
  change L.coeff t A ≤ if t = t ∧ A ∈ L.markers t then cf A else L.coeff t A
  split
  · rename_i hA
    exact le A hA.2
  · exact le_rfl

omit [Fintype ι] in
/-- The shape of the image of an injectively keyed set. -/
theorem shapeImage {S A : Finset ι} (k : ι → Key) (inj : Set.InjOn k S) (sub : A ⊆ S) :
    shape id (A.image k) = shape k A := by
  funext i
  simp only [shape, Sieve.Later.counts, Sieve.Later.part, Function.comp_apply, id]
  rw [filter_image, card_image_of_injOn (inj.mono fun x hx => sub (mem_filter.mp hx).1)]

/-- M5: selection at a middle slot whose marker products carry early coefficients. -/
theorem pricedSelEarly (L : Layout ι) {t : Slot} (diff : t ≠ L.first)
    {D O : ι} {S : Finset ι} (distinct : D ≠ O) (hd : D ∉ S) (ho : O ∉ S)
    (d : ∀ x, (L.atSite x).role = .direct t → x = D)
    (o : ∀ x, (L.atSite x).role = .outer t → x = O)
    (k : ι → Key) (validAt : ∀ x ∈ S, Grid.valid (k x)) (inj : Set.InjOn k S)
    (K : Uniform2752InteriorBandTariff.Consts) (R : Transform.Rates) (m : Transform.Matched K R) (q c : ℕ)
    (check : Words.complete K q c = true)
    (fam : L.markers t = family k S (polynomial K q c))
    (early : ∀ A ∈ L.markers t,
      L.coeff t A = Reentry.InteriorFold.Joint.earlyCoeff K q c (A.image k))
    (P : ι → ℚ) (pos : ∀ x, 0 ≤ P x)
    (y : List ℕ) (len : y.length = 10) (cap : ∀ i, (y.drop 2).getD i 0 ≤ R.unit)
    (h : 0 < Fees.numerator R (tariff K q c) y)
    (cd : L.cost t P {D} ≤ (y.getD 0 0 : ℚ) / R.unit)
    (co : L.cost t P {O} ≤ (y.getD 1 0 : ℚ) / R.unit)
    (pay : ∀ x ∈ S, P x / 2048 ≤ Fees.price K.unit (y.drop 2) (kind (k x)))
    (ad : Fees.alpha R (tariff K q c) y 0 ≤ L.donor D)
    (ao : Fees.alpha R (tariff K q c) y 1 ≤ L.donor O)
    (am : ∀ x ∈ S, Fees.alpha R (tariff K q c) y (2+(kind (k x)).val) ≤ L.donor x)
    (J : Finset ι) :
    ∑ A ∈ (L.model.Mon t).filter (fun A => J ⊆ A), L.coeff t A * ∏ s ∈ A, P s / 2048 ≤
      Fees.H R (tariff K q c) y * ∏ x ∈ J, L.donor x := by
  refine L.pricedSelLe diff distinct hd ho d o k validAt inj K R m q c check fam ?_ P pos y len
    cap h cd co pay ad ao am J
  intro A hA
  have sub : A ⊆ S := by
    rw [fam] at hA
    exact mem_powerset.mp (mem_filter.mp hA).1
  rw [early A hA, ← shapeImage k inj sub]
  exact Reentry.InteriorFold.Joint.earlyUnique K q c (A.image k)

variable {K : Uniform2752InteriorBandRates.Consts} {P : Uniform2752InteriorBandPrice.Consts}
    {I : Uniform2752InteriorBandRates.Inputs}
    {v : List (List ℕ)} {B : Uniform2752InteriorBandTariff.Consts}

/-- M5 at a middle slot `I.j < t ≤ 35`: the slot's computed fee pays selection,
with the price inputs read from `middleSlot`. -/
theorem middleSel (L : Layout ι) {t : Slot} (h : Cert K P I v) (pos : Positive K I) (f : Fin 8)
    (first : L.first.val = I.j) (post : I.j < t.val) (late : t.val ≤ 35)
    (mt : Transform.Matched B P) (q c : ℕ)
    (rate : I.tariffOf (I.cover.getD t.val 0) = tariff B q c)
    (unit : K.unit = P.unit) (cost : K.cost = P.cost) (alpha : K.alpha = P.alpha)
    (scale : K.unit = 2048*K.u)
    (wcap : vmax (Uniform2752InteriorBandRates.window K I (v.take t.val) t.val f.val) ≤ K.unit)
    {D O : ι} {S : Finset ι} (distinct : D ≠ O) (hd : D ∉ S) (ho : O ∉ S)
    (d : ∀ x, (L.atSite x).role = .direct t → x = D)
    (o : ∀ x, (L.atSite x).role = .outer t → x = O)
    (k : ι → Key) (validAt : ∀ x ∈ S, Grid.valid (k x)) (inj : Set.InjOn k S)
    (check : Words.complete B q c = true)
    (fam : L.markers t = family k S (polynomial B q c))
    (early : ∀ A ∈ L.markers t,
      L.coeff t A = Reentry.InteriorFold.Joint.earlyCoeff B q c (A.image k))
    (Q : ι → ℚ) (qpos : ∀ x, 0 ≤ Q x)
    (cd : L.cost t Q {D} ≤ ((Uniform2752InteriorBandRates.window K I (v.take t.val) t.val f.val).getD 0 0 : ℚ) / K.unit)
    (co : L.cost t Q {O} ≤ ((Uniform2752InteriorBandRates.window K I (v.take t.val) t.val f.val).getD 1 0 : ℚ) / K.unit)
    (sites : ∀ x ∈ S, Q x ≤ (slotSite K I v t f (t.val+2+(k x).1.val) : ℚ)/K.u)
    (ad : ((v.getD t.val zero10).getD 0 0 : ℚ)/K.alpha ≤ L.donor D)
    (ao : ((v.getD t.val zero10).getD 1 0 : ℚ)/K.alpha ≤ L.donor O)
    (am : ∀ x ∈ S, ((v.getD t.val zero10).getD (2+(kind (k x)).val) 0 : ℚ)/K.alpha ≤ L.donor x)
    (J : Finset ι) :
    ∑ A ∈ (L.model.Mon t).filter (fun A => J ⊆ A), L.coeff t A * ∏ s ∈ A, Q s / 2048 ≤
      ((readSlot K P I t f).fee : ℚ)/K.cost * ∏ x ∈ J, L.donor x := by
  have diff : t ≠ L.first := by
    intro e
    rw [← e] at first
    omega
  obtain ⟨len, ycap, ypos, fee, alph, firsts, marks⟩ :=
    middleSlot (K := K) (R := P) (I := I) (v := v) (t := t) (B := B)
      h pos f post late mt q c rate unit cost alpha scale wcap
  rw [fee]
  refine L.pricedSelEarly diff distinct hd ho d o k validAt inj B P mt q c check fam early Q qpos
    _ len ycap ypos (cd.trans (firsts 0 (by decide))) (co.trans (firsts 1 (by decide)))
    (fun x hx => ?_) ((alph 0).trans ad) ((alph 1).trans ao) (fun x hx => (alph _).trans (am x hx)) J
  have hv := validAt x hx
  refine le_trans ?_ (marks (k x) hv)
  exact div_le_div_of_nonneg_right (sites x hx) (by norm_num)

#print axioms pricedSelLe
#print axioms shapeImage
#print axioms pricedSelEarly
#print axioms middleSel
end
end Short2755.Primary.RootGame.Alias29.Contacts.BandSites.Layout
