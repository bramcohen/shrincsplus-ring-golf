import Uniform2754ChainWarmProofTraceMachine
import Uniform2754ChainWarmProofTraceGroups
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
namespace Upper

abbrev Offers := Bool → Key → ℕ → ℕ

theorem bound {R : ℕ} (P : Shelf) (unit u p k q : ℕ) (K : PolicyRow) (I : Finset Key)
    (w : Key → ℕ) (d : ℕ) (b : Key) (same : ∀ x ∈ I,bucket x = b)
    (v : Offers) (up : ∀ x ∈ I, ∀ j ≤ b.live, ∀ z, price P unit u p x z j ≤ v z x j)
    (fit : ∀ z,batch 1 (b.live+1) I w (v z) < R) (f : Row → ℚ) (nn : ∀ r,0 ≤ f r) :
    rank k q (lanes P unit u) K p (keyMass I w d) f ≤
    readBatch R (b.live+1) (batch R (b.live+1) I w (v false)) (d*unit)
      (fun j => f (chooseRow K p (b.next j 0))) +
    readBatch R (b.live+1) (batch R (b.live+1) I w (v true)) (d*unit)
      (fun j => f (chooseRow K p (b.next j 1))) := by
  rw [batchExact _ _ _ (fit false),batchExact _ _ _ (fit true),←sum_add_distrib]
  unfold rank keyMass
  apply sum_le_sum
  intro x hx
  have h := up x hx
  rw [←same x hx] at h ⊢
  simp only [bucketNext,←mul_add,←sum_add_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sum_le_sum
  intro j hj
  have e := h j (Nat.lt_succ_iff.mp (mem_range.mp hj))
  simp only [←priceEq]
  exact add_le_add
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (e false)) (by positivity)) (nn _))
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (e true)) (by positivity)) (nn _))

def expanded (v : Offers) (unit p d scale : ℕ) (K : PolicyRow)
    (I Y : Finset Key) (w R : Key → ℕ) : SumAt Row := fun f =>
  ∑ b ∈ Y,
    let hits := I.filter (fun x => bucket x = b)
    let data := fun z => batch (R b) (b.live+1) hits w (v z)
    rounded (R b) (b.live+1) (data false) (d*unit) scale
      (fun j => f (chooseRow K p (b.next j 0))) +
    rounded (R b) (b.live+1) (data true) (d*unit) scale
      (fun j => f (chooseRow K p (b.next j 1)))

theorem rankTable {unit d scale : ℕ} (P : Shelf) (u p k q : ℕ) (K : PolicyRow)
    (I Y : Finset Key) (w R : Key → ℕ) (hd : 0 < d) (hi : 0 < scale) (hp : 0 < unit)
    (groups : ∀ s ∈ I, bucket s ∈ Y)
    (v : Offers) (up : ∀ x ∈ I, ∀ j ≤ x.live+x.arrivals, ∀ z, price P unit u p x z j ≤ v z x j)
    (fit : ∀ b ∈ Y, ∀ z,batch 1 (b.live+1) (I.filter (fun x => bucket x = b)) w (v z) < R b) :
    Dominates (rank k q (lanes P unit u) K p (keyMass I w d)) (expanded v unit p d scale K I Y w R) := by
  intro f nn
  unfold expanded rank keyMass
  rw [←sum_fiberwise_of_maps_to groups]
  apply sum_le_sum
  intro b hb
  refine (bound P unit u p k q K _ w d b (fun x h => (mem_filter.mp h).2)
    v ?_ (fit b hb) f nn).trans ?_
  · intro x hx
    rw [←(mem_filter.mp hx).2]
    exact up x (mem_filter.mp hx).1
  exact add_le_add
    (priceRound _ _ _ (by positivity) hi _ (fun j _ => nn _)).1
    (priceRound _ _ _ (by positivity) hi _ (fun j _ => nn _)).1
end Upper
end Forward
end

namespace Forward

namespace RoundedRates
open Machine (State frontBase keyList pairCost soundGroups bucketSize)
open _root_.Uniform2754.Small.Packed (limb)

abbrev Quote := ℕ → ℕ → ℕ → ℕ → Bool → ℕ
def offers (V : Quote) : Upper.Offers := fun z x j => V x.live x.arrivals x.late j z
def together (V : Quote) (l n t j : ℕ) := V l n t j false + V l n t j true

def Above (P : Shelf) (unit u p : ℕ) (V : Quote) :=
  ∀ x : Key, x.live+x.arrivals≤28 → x.late≤x.arrivals → ∀ j ≤ x.live+x.arrivals, ∀ z,
    price P unit u p x z j ≤ offers V z x j

def issuedMass (V : Quote) (unit p d scale : ℕ) (I : Finset Key) (w R : Key → ℕ)
    (e : Emission) :=
  let b := e.1
  let hits := I.filter (fun x => bucket x = b)
  let data := batch (R b) (b.live+1) hits w (offers V e.2.1)
  up (limb (R b) data e.2.2) (d*unit) scale

theorem bucketSum (V : Quote) (unit p d scale : ℕ) (K : PolicyRow)
    (I B : Finset Key) (w R : Key → ℕ) :
    Upper.expanded (offers V) unit p d scale K I B w R =
      (fun f : Row → ℚ => ∑ e ∈ emitted B,
        (issuedMass V unit p d scale I w R e:ℚ)/scale * f (chooseRow K p (issue e))) := by
  funext f
  unfold Upper.expanded emitted
  rw [sum_sigma]
  apply sum_congr rfl
  intro b hb
  have bo : (univ : Finset Bool) = {false,true} := by decide
  rw [sum_product,bo,sum_insert (by decide),sum_singleton]
  rfl

theorem posted (V : Quote) (unit p d scale q : ℕ) (K : PolicyRow)
    (I B : Finset Key) (w R : Key → ℕ) (ok : ∀ b ∈ B,bucket b=b)
    (size : ∀ b ∈ B,b.live ≤ q) :
    let M := issuedMass V unit p d scale I w R
    Upper.expanded (offers V) unit p d scale K I B w R =
      rowMass (((emitted B).filter (fun e => K p (issue e) ∧ 0 < M e)).image issue)
        (fun s => M (lookupEmission s)) scale +
      wild q scale (lost K p (emitted B) issue M) := by
  rw [bucketSum]
  refine dispatch _ _ _ _ _ _ _ _ (refund ok) ?_
  intro e he
  obtain ⟨hb,hp⟩ := mem_sigma.mp he
  exact (Nat.lt_succ_iff.mp (mem_range.mp (mem_product.mp hp).2)).trans (size _ hb)

theorem mixed {u q d scale unit : ℕ} (P : Shelf) (V : Quote) (k p : ℕ) (K : PolicyRow)
    (I Y : Finset Marked) (w R : Marked → ℕ) (J B : Finset Key) (v W : Key → ℕ)
    (hu : Width u) (hq : q ≤ 28) (hd : 0 < d) (hi : 0 < scale)
    (hp : 0 < unit) (hs : ∀ s ∈ I,Sound s q)
    (groups : ∀ s ∈ I, young s ∈ Y)
    (fit : ∀ y ∈ Y, ageTotal 1 (denom u (index p)) (numer u (index p)) q
      (I.filter (fun x => young x = y)) w < R y)
    (buckets : ∀ x ∈ J, bucket x ∈ B)
    (ceilings : ∀ x ∈ J, ∀ j ≤ x.live+x.arrivals, ∀ z, price P unit u p x z j ≤ offers V z x j)
    (capacity : ∀ b ∈ B, ∀ z,batch 1 (b.live+1) (J.filter (fun x => bucket x = b))
      v (offers V z) < W b)
    (H : Finset Marked) (a : Marked → ℕ) (z : ℕ → ℕ) (good : ∀ s ∈ H,Sound s q)
    (age : Dominates (fromYoung u q k p d scale I Y w R) (keyMass J v scale))
    (after : Dominates (Upper.expanded (offers V) unit p scale scale K J B v W)
      (rowMass H a scale + wild q scale z))
    (M : ℕ → ℕ → ℕ → ℕ) (old : ℕ → ℕ)
    (rates : ∀ l ≤ q, ∀ n ≤ q-l, n < k → ∀ j ≤ l+n, ∀ t ≤ n,
      both P unit u p l n t j ≤ M l n j) :
    Below q (push u k q (lanes P unit u) K p (rowMass I w d + wild q scale old))
      (rowMass H a scale + wild q scale (fun j => z j + up (projected q k M old j) unit 1)) := by
  have eq : wild q scale (fun j => z j + up (projected q k M old j) unit 1) =
      wild q scale z + wild q scale (fun j => up (projected q k M old j) unit 1) := by
    funext f
    simp only [wild, Pi.add_apply,Nat.cast_add,add_div,add_mul,sum_add_distrib]
  rw [eq,←add_assoc]
  apply parallel
  · exact completed P unit u p k q K I w d J v scale _ (guardMixed _ _ _ good)
      ((startGroups k p I Y w R hu hq hd hi hs groups fit).trans age)
      ((Upper.rankTable P u p k q K J B v W hi hi hp buckets (offers V) ceilings capacity).trans after)
  exact wildStep hp hi u k q p _ K M old
    (fun l hl n hn hk j hj => majorBound _ _ _ _ _ _ _ _ (rates l hl n hn hk j hj))

def rankBase (V : Quote) (J : Finset Key) (v : Key → ℕ) (b : Key) :=
  let cost := fun z => batch 1 (b.live+1) (J.filter (fun x => bucket x = b))
      v (offers V z)
  max (cost true) (cost false) + 1

def charges (V : Quote) (l n j : ℕ) :=
  (range (n+1)).sup (fun t => together V l n t j)

def send (V : Quote) (unit u q k p scale : ℕ) (K : PolicyRow)
    (J : Finset Key) (v : Key → ℕ) (old : ℕ → ℕ) : State :=
  let B := J.image bucket
  let m := issuedMass V unit p scale scale J v (rankBase V J v)
  let E := emitted B
  ⟨(E.filter (fun e => K p (issue e) ∧ 0 < m e)).image issue,
    fun s => m (lookupEmission s),
    fun j => lost K p E issue m j + up (projected q k (charges V) old j) unit 1⟩

def advance (V : Quote) (unit u q k p d scale : ℕ) (K : PolicyRow) (S : State) : State :=
  let R := frontBase u q p S
  let Y := S.retained.image young
  let I := flights q Y
  let m := flightMass u q k p d scale S.retained S.fineWeight R
  send V unit u q k p scale K (keyList I m) (pairCost I m) S.fallbackWeight

theorem validSend (V : Quote) (unit u q k p scale : ℕ) (K : PolicyRow)
    (J : Finset Key) (v : Key → ℕ) (old : ℕ → ℕ) :
    (send V unit u q k p scale (Machine.gate q K) J v old).valid q := by
  intro s hs
  obtain ⟨e,h,rfl⟩ := mem_image.mp hs
  have keep := (mem_filter.mp h).2.1
  by_contra bad
  simp [Machine.gate,bad] at keep

theorem within {q : ℕ} {Y : Finset Marked} (good : ∀ y ∈ Y,young y=y ∧ Sound y q)
    (w : Arrival → ℕ) (x : Key) (hx : x ∈ keyList (flights q Y) w) :
    x.live+x.arrivals ≤ q ∧ x.late ≤ x.arrivals := by
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨y,h,o,m⟩,hp,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  simp only [mem_sigma,mem_product,mem_range,Nat.lt_succ_iff] at hp
  have ok := (good y hp.1).2
  simp only [Sound,Counts.size,decodeFlight,Arrival.key,compress] at ok hp ⊢
  omega

theorem step {unit u q d scale : ℕ} (P : Shelf) (V : Quote) (k p : ℕ) (above : Above P unit u p V) (K : PolicyRow) (S : State)
    (hu : Width u) (hq : q ≤ 28) (hd : 0 < d) (hi : 0 < scale)
    (hp : 0 < unit) (hs : S.valid q) :
    Below q (push u k q (lanes P unit u) (Machine.gate q K) p (S.read q d scale))
      ((advance V unit u q k p d scale (Machine.gate q K) S).read q scale scale) := by
  let R := frontBase u q p S
  let Y := S.retained.image young
  let I := flights q Y
  let m := flightMass u q k p d scale S.retained S.fineWeight R
  let J := keyList I m
  let v := pairCost I m
  let B := J.image bucket
  let W := rankBase V J v
  let tax := issuedMass V unit p scale scale J v W
  let E := emitted B
  let out := send V unit u q k p scale (Machine.gate q K) J v S.fallbackWeight
  have ok : ∀ b ∈ B,bucket b=b := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    simp [bucket]
  have size : ∀ b ∈ B,b.live ≤ q := bucketSize (soundGroups hs) m
  refine mixed P V k p (Machine.gate q K) S.retained Y S.fineWeight R J B v W
    hu hq hd hi hp hs (fun s h => mem_image_of_mem _ h)
    (fun y _ => Nat.lt_succ_self _) (fun x h => mem_image_of_mem _ h) ?_ ?_
    out.retained out.fineWeight (lost (Machine.gate q K) p E issue tax)
    (validSend V unit u q k p scale K J v S.fallbackWeight) ?_ ?_ (charges V) S.fallbackWeight ?_
  · intro x hx
    have a := within (soundGroups hs) m x hx
    exact above x (a.1.trans hq) a.2
  · intro b hb z
    cases z
    · exact Nat.lt_succ_of_le (le_max_right ..)
    exact Nat.lt_succ_of_le (le_max_left ..)
  · rw [flightSum]
    exact gatherTwo I J m v scale (flightLegal (soundGroups hs))
      (fun a ha h => mem_image_of_mem _ (mem_filter.mpr ⟨ha,h⟩)) (fun _ _ => le_rfl)
  · rw [posted V unit p scale scale q (Machine.gate q K) J B v W ok size]
    exact fun _ _ => le_rfl
  intro l hl n hn hk j hj t ht
  have e := above ⟨l,n,t,0,0,0,0⟩ (by dsimp;omega) ht j hj
  exact le_trans (Nat.add_le_add (e false) (e true))
    (Finset.le_sup (f:=fun r => together V l n r j) (mem_range.mpr (by omega : t < n+1)))
end RoundedRates
end Forward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
