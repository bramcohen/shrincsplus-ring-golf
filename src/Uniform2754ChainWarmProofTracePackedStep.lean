import Uniform2754ChainWarmProofTraceWideBits
import Uniform2754ChainWarmProofTraceRounded
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
open Polynomial _root_.Uniform2754.ChainRimPack
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (Current)
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
namespace Forward

namespace RoundedRates

namespace Direct
open Machine (pairCost keyList)
open _root_.Uniform2754.Small.Packed (limb)

theorem pairEq {q : ℕ} (I : Finset Arrival) (w : Arrival → ℕ)
    (valid : ∀ a ∈ I,a.legal q) (b : Key) :
    pairCost I w b = ∑ a ∈ I.filter (fun a => a.key=b), w a := by
  apply le_antisymm _ (atMostTwo I valid w b)
  let f := fun a => if a ∈ I ∧ a.key=b then w a else 0
  have neq : retrieve b 0 ≠ retrieve b 1 := fun e =>
    Nat.zero_ne_one (congrArg Arrival.tagged e)
  change f (retrieve b 0) + f (retrieve b 1) ≤ _
  rw [← sum_pair neq]
  calc
    _ ≤ ∑ a ∈ ({retrieve b 0,retrieve b 1} ∪ I : Finset Arrival), f a :=
      sum_le_sum_of_subset_of_nonneg subset_union_left (by intros; exact Nat.zero_le _)
    _ = ∑ a ∈ I.filter (fun a => a.key=b), w a := by
      rw [show f = (fun a => if a ∈ I ∧ a.key=b then w a else 0) by rfl,←sum_filter]
      congr 1
      ext a
      simp only [mem_filter,mem_union]
      tauto

theorem collapse {q : ℕ} (I : Finset Arrival) (w : Arrival → ℕ)
    (valid : ∀ a ∈ I,a.legal q) (f : Key → ℕ) :
    ∑ x ∈ keyList I w,pairCost I w x * f x = ∑ a ∈ I,w a * f a.key := by
  simp only [pairEq I w valid,sum_mul,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  by_cases h : w a=0
  · simp [h]
  have hk : a.key ∈ keyList I w := mem_image_of_mem _ (mem_filter.mpr ⟨ha,Nat.pos_of_ne_zero h⟩)
  simp [hk]

def directSum (V : Quote) (I : Finset Arrival) (w : Arrival → ℕ) (e : Emission) :=
  ∑ a ∈ I, w a *
    (if bucket a.key=e.1 then offers V e.2.1 a.key e.2.2 else 0)

theorem paid {q : ℕ} (I : Finset Arrival) (w : Arrival → ℕ)
    (valid : ∀ a ∈ I,a.legal q) (V : Quote) (unit p d scale : ℕ)
    (e : Emission) (he : e.2.2 ≤ e.1.live) :
    issuedMass V unit p d scale (keyList I w) (pairCost I w)
      (rankBase V (keyList I w) (pairCost I w)) e =
    up (directSum V I w e) (d*unit) scale := by
  unfold issuedMass
  dsimp only
  rw [unpack _ _ _ _ _ (Nat.lt_succ_of_le he),sum_filter]
  · unfold directSum
    rw [←collapse I w valid (fun x => if bucket x=e.1 then offers V e.2.1 x e.2.2 else 0)]
    simp only [mul_ite,mul_zero]
  unfold rankBase
  cases e.2.1
  · exact Nat.lt_succ_of_le (le_max_right ..)
  exact Nat.lt_succ_of_le (le_max_left ..)
end Direct
end RoundedRates
end Forward
end

namespace Forward

namespace RoundedRates

namespace Direct
open Machine (pairCost keyList)
open _root_.Uniform2754.Small.Packed (limb)

def bundle (V : Quote) (I : Finset Arrival) (w : Arrival → ℕ)
    (b : Key) (z : Bool) (R : ℕ) :=
  batch R (b.live+1) (I.filter (fun a => bucket a.key=b))
    w (fun a => offers V z a.key)

theorem extracted (V : Quote) (I : Finset Arrival) (w : Arrival → ℕ)
    (b : Key) (z : Bool) (R : ℕ) (fit : bundle V I w b z 1 < R)
    (j : ℕ) (hj : j≤b.live) :
    limb R (bundle V I w b z R) j = directSum V I w ⟨b,z,j⟩ := by
  unfold bundle
  rw [unpack _ _ _ fit _ (Nat.lt_succ_of_le hj),sum_filter]
  simp only [directSum,mul_ite,mul_zero]

theorem shiftEq (p x j : ℕ) :
    WarmCore.Bits.part p x j = limb (2^p) x j := by
  simp only [limb,WarmCore.Bits.part,Nat.shiftRight_eq_div_pow,pow_mul]

theorem readRounded (p x m s j : ℕ)
    (h : limb (2^p) m j = 2^(p-s)-1) :
    limb (2^p) (WarmCore.Bits.scale x m s) j = limb (2^p) x j / 2^s := by
  simp only [←shiftEq] at h ⊢
  exact WarmCore.Bits.fixed p x m s j h

theorem divScale (x d unit : ℕ) (hd : 0 < d) (hu : 0 < unit) :
    up x (d*unit) d = (x+(unit-1))/unit := by
  have h : 0<d*unit := Nat.mul_pos hd hu
  have a := Nat.div_add_mod (x+(unit-1)) unit
  have b := Nat.mod_lt (x+(unit-1)) hu
  unfold up
  apply Nat.div_eq_of_lt_le
  · have hx : ((x+(unit-1))/unit)*unit < x+unit := by
      rw [Nat.mul_comm];omega
    have ht := Nat.mul_lt_mul_of_pos_right hx hd
    rw [Nat.add_mul] at ht
    rw [Nat.mul_comm d unit,←Nat.mul_assoc] 
    omega
  · have hx : x ≤ ((x+(unit-1))/unit)*unit := by
      rw [Nat.mul_comm];omega
    have ht := Nat.mul_le_mul_right d hx
    rw [Nat.add_mul,one_mul,Nat.mul_comm d unit,←Nat.mul_assoc]
    rw [Nat.mul_comm d unit] at h
    omega

#print axioms readRounded
def chargeWord (p s : ℕ) (V : Quote) (I : Finset Arrival) (w : Arrival → ℕ)
    (b : Key) (z : Bool) :=
  let R := 2^p
  let data := bundle V I w b z R + vec R (b.live+1) (fun _ => 2^s-1)
  let mask := vec R (b.live+1) (fun _ => 2^(p-s)-1)
  WarmCore.Bits.scale data mask s

theorem flatBundle (V : Quote) (I : Finset Arrival) (w : Arrival → ℕ)
    (b : Key) (z : Bool) (R : ℕ) :
    bundle V I w b z R = vec R (b.live+1) (fun j => directSum V I w ⟨b,z,j⟩) := by
  simp only [bundle,batch,vec,directSum,mul_sum,sum_mul,sum_filter,mul_ite,
    mul_zero,ite_mul,zero_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  by_cases ha : bucket a.key=b <;> simp [ha]

theorem chargeAt {q : ℕ} (p s d : ℕ) (hd : 0 < d) (V : Quote)
    (I : Finset Arrival) (w : Arrival → ℕ) (valid : ∀ a ∈ I,a.legal q)
    (b : Key) (z : Bool) (fit : bundle V I w b z 1 + 2^s ≤ 2^p)
    (j : ℕ) (hj : j≤b.live) :
    limb (2^p) (chargeWord p s V I w b z) j = issuedMass V (2^s) 0 d d
      (keyList I w) (pairCost I w) (rankBase V (keyList I w) (pairCost I w)) ⟨b,z,j⟩ := by
  have pos : 0 < (2:ℕ)^p := by positivity
  have ps : 0 < (2:ℕ)^s := by positivity
  have packet : ∀ x : ℕ → ℕ, (∀ i < b.live+1,x i < 2^p) →
      limb (2^p) (vec (2^p) (b.live+1) x) j = x j := by
    intro x h
    rw [limb,←_root_.Alias29.Radix.field]
    exact _root_.Alias29.Radix.extract _ pos _ _ h _ (Nat.lt_succ_of_le hj)
  have mask : limb (2^p) (vec (2^p) (b.live+1) (fun _ => 2^(p-s)-1)) j = 2^(p-s)-1 := by
    apply packet
    intro _ _
    have e : (2:ℕ)^(p-s) ≤ 2^p := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [paid I w valid V _ _ _ _ _ hj,divScale _ _ _ hd ps]
  unfold chargeWord
  dsimp only
  rw [readRounded _ _ _ _ _ mask,flatBundle]
  have plus (f g : ℕ → ℕ) : vec (2^p) (b.live+1) f + vec (2^p) (b.live+1) g =
      vec (2^p) (b.live+1) (fun i => f i + g i) := by
    simp only [vec,add_mul,sum_add_distrib]
  rw [plus,packet]
  intro i hi
  rw [flatBundle,vec] at fit
  simp only [one_pow,mul_one] at fit
  have h := single_le_sum (f:=fun j => directSum V I w ⟨b,z,j⟩)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  omega

#print axioms chargeAt

end Direct
end RoundedRates
namespace Limit

def constrain (K : PolicyRow) (p cap : ℕ) (s : Marked) :=
  decide (s.base.lit+s.base.one≤cap) && K p s

def term (A : PairCharges) (p : ℕ) (K : PolicyRow) (f : Row → ℚ)
    (s : Marked) (n t h : ℕ) :=
  ∑ j ∈ range (s.base.lit+n+1),
    (A (index p) ∅ s.base.lit n t j false * f (chooseRow K p (s.step j n t h 0)) +
    A (index p) ∅ s.base.lit n t j true * f (chooseRow K p (s.step j n t h 1)))

def permitted (K : PolicyRow) (p cap : ℕ) :=
  ∀ s : Marked, cap < s.base.lit+s.base.one → K p s = false

def excess (cap : ℕ) (A : PairCharges) (p l n j : ℕ) :=
  if cap < l+n then majorant A p l n j else 0

theorem divide (u k q p cap : ℕ) (hu : Width u) (K : PolicyRow) (ok : permitted K p cap)
    (A : PairCharges) (f : Row → ℚ) (pos : ∀ l,0 ≤ f (.inr l))
    (s : Marked) (hs : Sound s q) :
    planned s (q-s.base.size) (current u (index p))
      (fun n t h => if n<k then term A p K f s n t h else 0) ≤
    planned s (q-s.base.size) (current u (index p))
      (fun n t h => if n<k then (if s.base.lit+n≤cap then term A p K f s n t h else 0) else 0) +
    fallback q k s.base.lit (excess cap A p s.base.lit) (fun j => f (.inr j)) := by
  let F := fun n => if n<k then ∑ j ∈ range (s.base.lit+n+1),
    excess cap A p s.base.lit n j * f (.inr j) else 0
  have nn (n) : 0 ≤ F n := by
    unfold F
    split
    · apply sum_nonneg
      intro j _
      apply mul_nonneg _ (pos j)
      unfold excess
      split
      · exact peakNN ..
      exact le_rfl
    exact le_rfl
  refine le_trans ?_ (add_le_add (le_refl _) (ChainRim.planCollapse hs (currentPos u (index p))
    (smallCurrent hu (index p)) nn))
  have plus (a b : ℕ → ℕ → ℕ → ℚ) :
      planned s (q-s.base.size) (current u (index p)) a +
      planned s (q-s.base.size) (current u (index p)) b =
      planned s (q-s.base.size) (current u (index p)) (fun n t h => a n t h+b n t h) := by
    simp only [planned,dualScan,scan,mul_add,sum_add_distrib]
  rw [plus]
  apply ChainRim.planOrder (currentPos ..) hs
  intro n t h r
  by_cases small : n<k
  · by_cases fits : s.base.lit+n≤cap
    · simp only [if_pos small,if_pos fits]
      exact le_add_of_nonneg_right (by simpa only [F,if_pos small] using nn n)
    simp only [if_pos small,if_neg fits,zero_add]
    apply sum_le_sum
    intro j hj
    have hj' : j ≤ s.base.lit+n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have g (z) : chooseRow K p (s.step j n t h z) = .inr j := by
      rw [chooseRow,if_neg]
      · rfl
      simp [ok _ (show cap < (s.step j n t h z).base.lit + (s.step j n t h z).base.one by
        simp only [Marked.step,Counts.advance];omega)]
    rw [g,g,←add_mul,excess,if_pos (by omega)]
    exact mul_le_mul_of_nonneg_right (peakUpper _ r.1) (pos j)
  simp only [if_neg small,zero_add]
  exact le_rfl

#print axioms divide
def smallLane (cap : ℕ) (f : Slot → ℚ) : Slot → ℚ
  | .inl x => if x.live+x.arrivals≤cap then f (.inl x) else 0
  | .inr _ => 0

def only (cap : ℕ) (F : SumAt Slot) : SumAt Slot := fun f => F (smallLane cap f)

def totals (I : Finset Marked) (w : Marked → ℕ) (l : ℕ) :=
  ∑ s ∈ I.filter (fun s => s.base.lit=l),w s

def excessPrice (cap : ℕ) (A : PairCharges) : PairCharges :=
  fun i m l n t j z => if cap < l+n then A i m l n t j z else 0

theorem overflow (cap : ℕ) (A : PairCharges) (p l n j : ℕ) :
    majorant (excessPrice cap A) p l n j = excess cap A p l n j := by
  by_cases above : cap < l+n
  · simp only [excess,majorant,excessPrice,if_pos above]
  simp only [excess,majorant,excessPrice,if_neg above]
  unfold peak
  apply le_antisymm _ (le_max_left ..)
  apply max_le le_rfl
  exact Finset.sup'_le _ _ (by simp)

theorem regroup (q d : ℕ) (I : Finset Marked) (w : Marked → ℕ)
    (hs : ∀ s ∈ I,Sound s q) (F : ℕ → ℚ) :
    ∑ s ∈ I,(w s:ℚ)/d * F s.base.lit =
      ∑ l ∈ range (q+1),(totals I w l:ℚ)/d * F l := by
  have hs' : ∀ s ∈ I,s.base.lit ∈ range (q+1) := by
    intro s h
    have a := hs s h
    simp only [Sound,Counts.size] at a
    rw [mem_range]
    omega
  rw [←sum_fiberwise_of_maps_to hs']
  apply sum_congr rfl
  intro l _
  simp only [totals,Nat.cast_sum,sum_div,sum_mul]
  apply sum_congr rfl
  intro s h
  rw [(mem_filter.mp h).2]

theorem dual {u q : ℕ} (P : Shelf) (unit k p cap d : ℕ) (K : PolicyRow)
    (hu : Width u) (ok : permitted K p cap)
    (I : Finset Marked) (w : Marked → ℕ) (hs : ∀ s ∈ I,Sound s q)
    (g : Row → ℚ) (pos : ∀ l,0≤g (.inr l)) :
    push u k q (lanes P unit u) K p (rowMass I w d) g ≤
    only cap (arrive u k q p (rowMass I w d)) (rankAt P unit u p K g) +
      push u k q (excessPrice cap (lanes P unit u)) K p (wild q d (totals I w)) g := by
  have cut : majorant (excessPrice cap (lanes P unit u)) p = excess cap (lanes P unit u) p := by
    funext l n j; exact overflow ..
  simp only [push,rank,arrive,wild,cut,only,rowMass]
  rw [←regroup q d I w hs (fun l => fallback q k l (excess cap (lanes P unit u) p l)
    (fun j => g (.inr j))),←sum_add_distrib]
  apply sum_le_sum
  intro s h
  rw [←mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (divide u k q p cap hu K ok (lanes P unit u) g pos s (hs s h)) ?_
  refine add_le_add ?_ le_rfl
  apply le_of_eq
  apply congrArg (planned s (q-s.base.size) (current u (index p)))
  funext n t c
  simp only [smallLane,rankAt,compress,Key.next,term,Marked.step,Counts.advance]
  rfl

#print axioms dual

def shortList (cap : ℕ) (I : Finset Arrival) :=
  I.filter (fun a => a.key.live+a.key.arrivals≤cap)

theorem active {u q d scale : ℕ} (k p cap : ℕ) (I Y : Finset Marked) (w R : Marked → ℕ)
    (hu : Width u) (hq : q ≤ 28) (hd : 0 < d) (hi : 0 < scale) (hs : ∀ s ∈ I,Sound s q)
    (groups : ∀ s ∈ I, young s ∈ Y)
    (valid : ∀ y ∈ Y,young y=y ∧ Sound y q)
    (fit : ∀ y ∈ Y, ageTotal 1 (denom u (index p)) (numer u (index p)) q
      (I.filter (fun x => young x = y)) w < R y) :
    let T := shortList cap (flights q Y)
    let a := flightMass u q k p d scale I w R
    Dominates (only cap (arrive u k q p (rowMass I w d)))
      (keyMass (Machine.keyList T a) (Machine.pairCost T a) scale) := by
  intro T a f nn
  have nz : ∀ x,0 ≤ smallLane cap f x := by
    rintro (x | l)
    · rw [smallLane]
      split
      · exact nn _
      exact le_rfl
    exact le_rfl
  have h := startGroups k p I Y w R hu hq hd hi hs groups fit (smallLane cap f) nz
  rw [flightSum] at h
  refine h.trans ?_
  refine le_trans ?_ (gatherTwo T (Machine.keyList T a) a (Machine.pairCost T a) scale
    (fun v hv => flightLegal valid v (mem_filter.mp hv).1)
    (fun v hv hm => mem_image_of_mem _ (mem_filter.mpr ⟨hv,hm⟩))
    (fun _ _ => le_rfl) f nn)
  simp only [T,a,shortList,sum_filter,smallLane,mul_ite,mul_zero,le_refl]

#print axioms active
open Machine (State frontBase keyList pairCost soundGroups bucketSize)
open RoundedRates (Quote Above offers together charges send validSend posted rankBase issuedMass within)

def limitedPrice (cap : ℕ) (V : Quote) (l n j : ℕ) :=
  if cap < l+n then RoundedRates.charges V l n j else 0

def extraWeight (cap : ℕ) (V : Quote) (unit q k : ℕ)
    (S : State) (j : ℕ) :=
  up (projected q k (limitedPrice cap V) (totals S.retained S.fineWeight) j) unit 1

def supplement (S : State) (fee : ℕ → ℕ) : State :=
  {S with fallbackWeight := fun j => S.fallbackWeight j + fee j}

def advance (cap : ℕ) (V : Quote) (unit u q k p scale : ℕ) (K : PolicyRow) (S : State) : State :=
  let R := frontBase u q p S
  let Y := S.retained.image young
  let I := shortList cap (flights q Y)
  let m := flightMass u q k p scale scale S.retained S.fineWeight R
  supplement (send V unit u q k p scale K (keyList I m) (pairCost I m) S.fallbackWeight)
    (extraWeight cap V unit q k S)

theorem valid (cap : ℕ) (V : Quote) (unit u q k p scale : ℕ) (K : PolicyRow) (S : State) :
    (advance cap V unit u q k p scale (Machine.gate q K) S).valid q :=
  validSend V unit u q k p scale K _ _ S.fallbackWeight

theorem combine {unit u q scale : ℕ} (P : Shelf) (V : Quote) (k p cap : ℕ)
    (above : Above P unit u p V) (K : PolicyRow) (S : State)
    (hu : Width u) (hq : q ≤ 28) (hi : 0 < scale)
    (hp : 0 < unit) (hs : S.valid q) (cut : permitted (Machine.gate q K) p cap) :
    Below q (push u k q (lanes P unit u) (Machine.gate q K) p (S.read q scale scale))
      ((advance cap V unit u q k p scale (Machine.gate q K) S).read q scale scale) := by
  let R := frontBase u q p S
  let Y := S.retained.image young
  let I := shortList cap (flights q Y)
  let m := flightMass u q k p scale scale S.retained S.fineWeight R
  let J := keyList I m
  let v := pairCost I m
  let B := J.image bucket
  let W := rankBase V J v
  let tax := RoundedRates.issuedMass V unit p scale scale J v W
  let E := emitted B
  let K' := Machine.gate q K
  let out := send V unit u q k p scale K' J v S.fallbackWeight
  let loss := lost K' p E issue tax
  let fine := rowMass out.retained out.fineWeight scale + wild q scale loss
  let fee := extraWeight cap V unit q k S
  let old := fun j => up (projected q k (RoundedRates.charges V) S.fallbackWeight j) unit 1
  have sub : J ⊆ keyList (flights q Y) m := by
    intro x hx
    obtain ⟨a,h,rfl⟩ := mem_image.mp hx
    exact mem_image_of_mem _ (mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩)
  have ok : ∀ b ∈ B,bucket b=b := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    simp [bucket]
  have size : ∀ b ∈ B,b.live ≤ q :=
    fun b hb => bucketSize (soundGroups hs) m b (image_mono bucket sub hb)
  have major : ∀ l ≤ q, ∀ n ≤ q-l, n<k → ∀ j ≤ l+n,
      majorant (lanes P unit u) p l n j ≤ (RoundedRates.charges V l n j:ℚ)/unit := by
    intro l hl n hn hk j hj
    apply majorBound
    intro t ht
    have e := above ⟨l,n,t,0,0,0,0⟩ (by dsimp;omega) ht j hj
    exact le_trans (Nat.add_le_add (e false) (e true))
      (Finset.le_sup (f:=fun r => together V l n r j) (mem_range.mpr (by omega : t < n+1)))
  have tail : Below q (push u k q (excessPrice cap (lanes P unit u)) K' p
      (wild q scale (totals S.retained S.fineWeight))) (wild q scale fee) := by
    apply wildStep hp hi u k q p _ K' (limitedPrice cap V)
    intro l hl n hn hk j hj
    rw [overflow,excess,limitedPrice]
    split
    · exact major l hl n hn hk j hj
    simp
  have splitEq :
      (advance cap V unit u q k p scale K' S).read q scale scale =
      fine + wild q scale fee + wild q scale old := by
    change rowMass out.retained out.fineWeight scale +
      wild q scale (fun j => loss j + old j + fee j) = _
    funext f
    simp only [fine,wild, Pi.add_apply,Nat.cast_add,add_div,add_mul,sum_add_distrib]
    ring
  rw [splitEq]
  refine parallel ?_ (wildStep hp hi u k q p _ K' _ _ major)
  have ast := active k p cap S.retained Y S.fineWeight R hu hq hi hi hs
    (fun _ h => mem_image_of_mem _ h) (soundGroups hs) (fun _ _ => Nat.lt_succ_self _)
  have bill : Dominates (rank k q (lanes P unit u) K' p (keyMass J v scale)) fine := by
    refine (Upper.rankTable P u p k q K' J B v W hi hi hp (fun _ h => mem_image_of_mem _ h)
      (offers V) ?_ ?_).trans ?_
    · intro x hx
      have a := RoundedRates.within (soundGroups hs) m x (sub hx)
      exact above x (a.1.trans hq) a.2
    · intro b hb z
      cases z
      · exact Nat.lt_succ_of_le (le_max_right ..)
      exact Nat.lt_succ_of_le (le_max_left ..)
    rw [RoundedRates.posted V unit p scale scale q K' J B v W ok size]
    exact fun _ _ => le_rfl
  intro f nn
  let g := fun x => max 0 (f x)
  have ng : ∀ r,0 ≤ g r := fun r => le_max_left ..
  have age := ast _ (rankAtNN P unit u p K' g ng)
  have guarded : Guarded q fine :=
    guardMixed _ _ _ (validSend V unit u q k p scale K J v S.fallbackWeight)
  have upper : only cap (arrive u k q p (rowMass S.retained S.fineWeight scale))
      (rankAt P unit u p K' g) ≤ fine f := by
    rw [←guarded f nn]
    exact age.trans (bill g ng)
  refine le_trans (dual P unit k p cap scale K' hu cut S.retained S.fineWeight hs f
    (fun l => nn (.inr l) trivial)) (add_le_add ?_ (tail f nn))
  refine le_trans ?_ upper
  simp only [only,smallLane,rankAt,arrive,rowMass,planned,dualScan,scan]
  apply sum_le_sum
  intro x _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hr := currentPos u (index p)
  iterate 5
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (by unfold Cohorts.unit; positivity)
  split_ifs
  · apply sum_le_sum
    intro j _
    exact add_le_add
      (mul_le_mul_of_nonneg_left (le_max_right ..) (chargedNN ..))
      (mul_le_mul_of_nonneg_left (le_max_right ..) (chargedNN ..))
  all_goals exact le_rfl
end Limit
end Forward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
