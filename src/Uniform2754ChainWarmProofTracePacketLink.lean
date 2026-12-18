import Uniform2754ChainWarmProofTracePacketCached
import Uniform2754ChainWarmProofTracePackedStep
import Uniform2754ChainWarmProofTraceWildApply
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

namespace RoundedRates

namespace Direct

namespace Lane
open WarmCore.Packet
open WarmCore.Token (large)
open _root_.Uniform2754.Small.Packed (limb)

def single (v l z j : ℕ) := if z == 1 && j == l then 0 else WarmCore.amount v (2*j+z)
def flat (v l j : ℕ) := if j≤l then single v l 0 j else single v l 1 (j-(l+1))
def size (l : ℕ) := l+l+1+1

theorem entriesEq (v l z r : ℕ) :
    WarmCore.Packet.entries v l z r = vec r (l+1) (single v l z) := by
  simp only [WarmCore.Packet.entries,Fallback.accEq,Fallback.addEq,vec,single,ite_mul,zero_mul]

theorem flatEq (v l r : ℕ) :
    vec r (size l) (flat v l) = WarmCore.Packet.entries v l 0 r + WarmCore.Packet.entries v l 1 r * r^(l+1) := by
  simp only [entriesEq,vec,show size l=l+1+(l+1) by unfold size;omega]
  rw [sum_range_add,sum_mul]
  congr 1
  · apply sum_congr rfl
    intro j hj
    simp only [flat,if_pos (Nat.lt_succ_iff.mp (mem_range.mp hj))]
  apply sum_congr rfl
  intro j hj
  simp only [flat,if_neg (show ¬l+1+j≤l by omega),Nat.add_sub_cancel_left]
  rw [pow_add,mul_assoc,mul_comm (r^(l+1))]

def atPos (x k : ℕ) := (x >>> (256*k)) % (2^256)
def source (D : WarmCore.Sheet) (x k : ℕ) := WarmCore.Packet.price D (atPos x k % 128)
def mass (x k : ℕ) := atPos x k >>> 7
def weighted (l : ℕ) (D : WarmCore.Sheet) (x len j : ℕ) :=
  ∑ k ∈ range len,mass x k * flat (source D x k) l j

theorem innerEq (a : WarmCore.Row) (x k : ℕ) :
    WarmCore.Packet.inner a x k = ∑ j ∈ range k,mass x j * a (atPos x j % 128) := by
  induction k with
  | zero => simp [WarmCore.Packet.inner]
  | succ k ih => rw [WarmCore.Packet.inner,ih,sum_range_succ];rfl

def Cache (l : ℕ) (D a b : WarmCore.Sheet) (x len : ℕ) :=
  ∀ k < len,
    WarmCore.Packet.price a (atPos x k%128) = WarmCore.Packet.bound (source D x k) l ∧
    WarmCore.Packet.price b (atPos x k%128) = WarmCore.Packet.join (source D x k) l

theorem readWord (l : ℕ) (D a b : WarmCore.Sheet) (x len : ℕ) (h : Cache l D a b x len) :
    WarmCore.Packet.inner (WarmCore.Packet.price a) x len = vec 1 (size l) (weighted l D x len) ∧
    WarmCore.Packet.inner (WarmCore.Packet.price b) x len = vec large (size l) (weighted l D x len) := by
  have eq (r : ℕ) : vec r (size l) (weighted l D x len) =
      ∑ k ∈ range len,mass x k * vec r (size l) (flat (source D x k) l) := by
    simp only [vec,weighted,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  constructor
  · rw [innerEq,eq]
    apply sum_congr rfl
    intro k hk
    rw [(h _ (mem_range.mp hk)).1,flatEq,one_pow,mul_one]
    rfl
  rw [innerEq,eq]
  apply sum_congr rfl
  intro k hk
  rw [(h _ (mem_range.mp hk)).2,flatEq]
  rfl

#print axioms readWord

theorem basic {l : ℕ} (a : ℕ) :
    a * WarmCore.Packet.units (l+l+1) = vec large (size l) (fun _ => a) := by
  simp only [WarmCore.Packet.units,Fallback.accEq,Fallback.addEq,vec,size,mul_sum]

theorem roundedFee (l : ℕ) (X : ℕ → ℕ)
    (fit : vec 1 (size l) X + 2^500 ≤ large)
    (j : ℕ) (hj : j < size l) :
    limb large (WarmCore.Packet.fee l (vec large (size l) X)) j = (X j + (2^500-1)) / 2^500 := by
  have pos : 0 < large := by unfold large;positivity
  have pick (x : ℕ → ℕ) (h : ∀ i < size l,x i < large) :
      limb large (vec large (size l) x) j = x j := by
    rw [limb,←_root_.Alias29.Radix.field]
    exact _root_.Alias29.Radix.extract _ pos _ _ h _ hj
  have mask : limb large ((2^524-1) * WarmCore.Packet.units (l+l+1)) j = 2^(1024-500)-1 := by
    rw [basic,pick]
    exact fun _ _ => by decide +kernel
  unfold WarmCore.Packet.fee
  dsimp only
  erw [readRounded _ _ _ _ _ mask]
  rw [basic]
  have plus (f g : ℕ → ℕ) : vec large (size l) f + vec large (size l) g =
      vec large (size l) (fun i => f i + g i) := by
    simp only [vec,add_mul,sum_add_distrib]
  erw [plus,pick]
  intro i hi
  rw [vec] at fit
  simp only [one_pow,mul_one] at fit
  have h := single_le_sum (f:=X) (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)
  omega

theorem replay (l : ℕ) (D a b : WarmCore.Sheet) (x len out : ℕ)
    (h : Cache l D a b x len) (pass : WarmCore.Packet.passCached l a b len x out = true)
    (j : ℕ) (hj : j < size l) {d : ℕ} (hd : 0<d) :
    limb large out j = up (weighted l D x len j) (d*2^500) d := by
  obtain ⟨lo,hi⟩ := readWord l D a b x len h
  simp only [WarmCore.Packet.passCached,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,lo,hi] at pass
  rw [←pass.2,divScale _ _ _ hd (by positivity)]
  exact roundedFee l _ pass.1 j hj

#print axioms replay

end Lane
namespace Inverse
open _root_.Uniform2754.Small.Packed (limb)
open Machine (frontBase)

theorem route {α β : Type} [DecidableEq β] (I : Finset α) (J : Finset β)
    (key : α → β) (restore : β → α) (f : α → ℕ) (g : β → ℕ)
    (maps : ∀ i ∈ I,key i ∈ J) (recover : ∀ i ∈ I,restore (key i) = i)
    (dominates : ∀ i ∈ I,f i ≤ g (key i)) :
    ∑ i ∈ I,f i ≤ ∑ j ∈ J,g j := by
  have inj : Set.InjOn key ↑I := by
    intro i hi j hj eq
    exact (recover i hi).symm.trans ((congrArg restore eq).trans (recover j hj))
  calc
    _ ≤ ∑ i ∈ I,g (key i) := sum_le_sum dominates
    _ = ∑ j ∈ I.image key,g j := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr maps) (by intros;exact Nat.zero_le _)

abbrev Coord := Σ n : ℕ, Σ _t : ℕ, ℕ

def choices (l : ℕ) : Finset Coord :=
  (range (l+1)).sigma fun n => (range (n+1)).sigma fun t => range (min t 1+1)

def coords (a : Arrival) : Coord := ⟨a.key.arrivals,a.key.late,a.tagged⟩

def sourceKey (b : Key) (n t : ℕ) : Key :=
  {b with live := b.live-n, arrivals := n, late := t}

def reconstruct (b : Key) (x : Coord) : Arrival :=
  retrieve (sourceKey b x.1 x.2.1) x.2.2

theorem sourceEq (a : Arrival) (b : Key) (e : bucket a.key=b) :
    sourceKey b a.key.arrivals a.key.late = a.key := by
  subst b
  simp [sourceKey,bucket]

theorem recovered {q : ℕ} (a : Arrival) (b : Key) (e : bucket a.key=b) (ha : a.legal q) :
    reconstruct b (coords a) = a ∧ coords a ∈ choices b.live := by
  have d := Arrival.restore ha
  constructor
  · rw [reconstruct,coords,sourceEq a b e]
    exact d.1
  subst b
  simp only [coords,choices,mem_sigma,mem_range,bucket,Arrival.key,compress]
  omega

def cost (b : Key) (W : Arrival → ℕ) (V : Quote) (z : Bool) (j : ℕ) (x : Coord) :=
  W (reconstruct b x) * V (b.live-x.1) x.1 x.2.1 j z

theorem directUpper {q : ℕ} (I : Finset Arrival) (w : Arrival → ℕ)
    (valid : ∀ a ∈ I,a.legal q) (W : Arrival → ℕ) (cap : ∀ a ∈ I,w a ≤ W a)
    (V : Quote) (e : Emission) :
    directSum V I w e ≤ ∑ x ∈ choices e.1.live,cost e.1 W V e.2.1 e.2.2 x := by
  unfold directSum
  simp only [mul_ite,mul_zero,←sum_filter]
  apply route _ _ coords (reconstruct e.1)
  · intro a h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact (recovered a e.1 hb (valid a ha)).2
  · intro a h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    exact (recovered a e.1 hb (valid a ha)).1
  intro a h
  obtain ⟨ha,hb⟩ := mem_filter.mp h
  rw [cost,(recovered a e.1 hb (valid a ha)).1]
  have h₁ : e.1.live-a.key.arrivals=a.key.live := by rw [←hb];simp [bucket]
  simp only [coords,h₁,offers]
  exact Nat.mul_le_mul_right _ (cap a ha)

def extend (y : Marked) (c C : ℕ) : Marked :=
  {y with base := {y.base with three := c},three := C}

def ages (q : ℕ) (y : Marked) : Finset (Σ _ : ℕ,ℕ) :=
  (range (q-y.base.size+1)).sigma fun c => range (min c 1+1)

def ageIndex (s : Marked) : Σ _ : ℕ,ℕ := ⟨s.base.three,s.three⟩

theorem ageUpper {q : ℕ} (I : Finset Marked) (w : Marked → ℕ)
    (hs : ∀ s ∈ I,Sound s q) (b : Marked → ℕ) (hw : ∀ s ∈ I,w s ≤ b s)
    (y : Marked) (a d R : ℕ) :
    ageTotal R a d q (I.filter (fun x => young x=y)) w ≤
    ∑ x ∈ ages q y,b (extend y x.1 x.2) * ageWord R a d q (extend y x.1 x.2) := by
  apply route _ _ ageIndex (fun x => extend y x.1 x.2)
  · intro s h
    obtain ⟨hi,rfl⟩ := mem_filter.mp h
    have ok := hs _ hi
    simp only [ageIndex,ages,young,Sound,Counts.size,mem_sigma,mem_range] at ok ⊢
    omega
  · intro s h
    obtain ⟨hi,rfl⟩ := mem_filter.mp h
    rfl
  intro s h
  obtain ⟨hi,rfl⟩ := mem_filter.mp h
  exact Nat.mul_le_mul_right _ (hw s hi)

#print axioms directUpper
#print axioms ageUpper

/-- All age histories for a given young profile. The older pair of counters is the only
    information lost by the projection. -/
def family (q : ℕ) (y : Marked) :=
  (ages q y).image fun x => extend y x.1 x.2

theorem memberSound {q : ℕ} {y : Marked} (hy : Sound y q)
    (s : Marked) (hs : s ∈ family q y) : Sound s q := by
  obtain ⟨⟨c,C⟩,h,rfl⟩ := mem_image.mp hs
  simp only [ages,mem_sigma,mem_range,extend,Sound,Counts.size] at h hy ⊢
  omega

theorem included {q : ℕ} {y : Marked} {I : Finset Marked}
    (h : ∀ s ∈ I,Sound s q) : I.filter (fun s => young s=y) ⊆ family q y := by
  intro s hs
  obtain ⟨hi,rfl⟩ := mem_filter.mp hs
  refine mem_image.mpr ⟨ageIndex s,?_,rfl⟩
  have ok := h s hi
  simp only [ageIndex,ages,young,Sound,Counts.size,mem_sigma,mem_range] at ok ⊢
  omega

def cover (u q p : ℕ) (W : Marked → ℕ) (y : Marked) (R : ℕ) :=
  ageTotal R (denom u (index p)) (numer u (index p)) q (family q y) W

theorem coverEq (u q p : ℕ) (W : Marked → ℕ) (y : Marked) (R : ℕ) :
    cover u q p W y R =
    ∑ x ∈ ages q y,W (extend y x.1 x.2) *
      ageWord R (denom u (index p)) (numer u (index p)) q (extend y x.1 x.2) := by
  have hinj : Function.Injective (fun x : Σ _ : ℕ,ℕ => extend y x.1 x.2) :=
    (show Function.LeftInverse ageIndex _ from fun x => by cases x;rfl).injective
  unfold cover ageTotal family
  rw [sum_image hinj.injOn]

theorem compareDigit {q u p R : ℕ} (S : Machine.State) (W : Marked → ℕ)
    (hq : q ≤ 28) (hd : denom u (index p) + numer u (index p) ≤ 4096)
    (valid : S.valid q) (hw : ∀ s ∈ S.retained,S.fineWeight s ≤ W s)
    (y : Marked) (hy : Sound y q) (fit : cover u q p W y 1 < R) (j : ℕ) :
    limb (frontBase u q p S y)
      (ageTotal (frontBase u q p S y) (denom u (index p)) (numer u (index p)) q
        (S.retained.filter (fun s => young s=y)) S.fineWeight) j ≤
    limb R (cover u q p W y R) j := by
  unfold cover at fit ⊢
  have good : ∀ s ∈ S.retained.filter (fun s => young s=y),Sound s q :=
    fun s h => valid s (mem_filter.mp h).1
  rw [ageDigit (R:=frontBase u q p S y) (by exact Nat.lt_succ_self _) hd hq good,
    ageDigit fit hd hq (memberSound hy)]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (included (y:=y) valid) ?_)
  · apply sum_le_sum
    intro s hs
    exact Nat.mul_le_mul_right _ (hw _ (mem_filter.mp hs).1)
  intros
  exact Nat.zero_le _

def tableMass (u q p d scale : ℕ) (W : Marked → ℕ) (R : ℕ) (x : Arrival) :=
  let y := x.y
  y.two.choose x.tagged * 4^x.tagged *
      ((y.base.two-y.two).choose x.ordinary * 2^x.ordinary) *
      up (limb R (cover u q p W y R) x.extra) (d * (denom u (index p))^(q-y.base.size)) scale

theorem tableUpper {q u p R : ℕ} (S : Machine.State) (W : Marked → ℕ)
    (hq : q ≤ 28) (hd : denom u (index p) + numer u (index p) ≤ 4096)
    (valid : S.valid q) (hw : ∀ s ∈ S.retained,S.fineWeight s ≤ W s)
    (k d scale : ℕ) (x : Arrival) (h : x.legal q) (fit : cover u q p W x.y 1 < R) :
    flightMass u q k p d scale S.retained S.fineWeight (frontBase u q p S) x ≤
    tableMass u q p d scale W R x := by
  unfold flightMass tableMass
  dsimp only
  split
  · apply Nat.mul_le_mul_left
    unfold up
    apply Nat.div_le_div_right
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul_right
    exact compareDigit S W hq hd valid hw x.y h.2.1 fit x.extra
  exact Nat.zero_le _

#print axioms tableUpper
