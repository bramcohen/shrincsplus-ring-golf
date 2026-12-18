import Uniform2754ChainWarmProofTraceEmit
import Uniform2754ChainWarmProofTraceFlights
import Uniform2754ChainWarmProofTracePrices
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward
namespace Machine

/-- Integer weights at one stage. The initial fine denominator is u^q and
    the later stages use the common scale for both lanes. -/
structure State where
  retained : Finset Marked
  fineWeight : Marked → ℕ
  fallbackWeight : ℕ → ℕ

def State.valid (S : State) (q : ℕ) := ∀ s ∈ S.retained,Sound s q

def State.read (S : State) (q d scale : ℕ) :=
  rowMass S.retained S.fineWeight d + wild q scale S.fallbackWeight

def initial (u q scale : ℕ) (K : PolicyRow) : State :=
  ⟨initialSet q K,fun s => seedMass u q s.base.lit,initialWild u q scale K⟩

def gate (q : ℕ) (K : PolicyRow) : PolicyRow :=
  fun p s =>
    let dec : Decidable (Sound s q) := by unfold Sound;infer_instance
    @ite Bool (Sound s q) dec (K p s) false

def frontBase (u q p : ℕ) (S : State) (y : Marked) :=
  ageTotal 1 (denom u (index p)) (numer u (index p)) q
    (S.retained.filter (fun x => young x = y)) S.fineWeight + 1

def keyList (I : Finset Arrival) (w : Arrival → ℕ) :=
  (I.filter (fun a => 0 < w a)).image Arrival.key

def pairCost (I : Finset Arrival) (w : Arrival → ℕ) (b : Key) :=
  (if retrieve b 0 ∈ I ∧ (retrieve b 0).key=b then w (retrieve b 0) else 0) +
  (if retrieve b 1 ∈ I ∧ (retrieve b 1).key=b then w (retrieve b 1) else 0)

def rankBase (P : Shelf) (unit u p : ℕ) (J : Finset Key) (v : Key → ℕ) (b : Key) :=
  let cost := fun z => batch 1 (b.live+1) (J.filter (fun x => bucket x = b))
      v (keyPrice P unit u p z)
  max (cost true) (cost false) + 1

def charges (P : Shelf) (unit u p l n j : ℕ) :=
  (range (n+1)).sup (fun t => both P unit u p l n t j)

def send (P : Shelf) (unit u q k p scale : ℕ) (K : PolicyRow)
    (J : Finset Key) (v : Key → ℕ) (old : ℕ → ℕ) : State :=
  let B := J.image bucket
  let m := issuedMass P unit u p scale scale J v (rankBase P unit u p J v)
  let E := emitted B
  ⟨(E.filter (fun e => K p (issue e) ∧ 0 < m e)).image issue,
    fun s => m (lookupEmission s),
    fun j => lost K p E issue m j + up (projected q k (charges P unit u p) old j) unit 1⟩

def advance (P : Shelf) (unit u q k p d scale : ℕ) (K : PolicyRow) (S : State) : State :=
  let R := frontBase u q p S
  let Y := S.retained.image young
  let I := flights q Y
  let m := flightMass u q k p d scale S.retained S.fineWeight R
  send P unit u q k p scale K (keyList I m) (pairCost I m) S.fallbackWeight

theorem soundGroups {q : ℕ} {S : State} (hs : S.valid q) :
    ∀ y ∈ S.retained.image young,young y=y ∧ Sound y q := by
  intro y hy
  obtain ⟨s,h,rfl⟩ := mem_image.mp hy
  have a := hs s h
  constructor
  · rfl
  simp only [Sound,young,Counts.size] at a ⊢
  omega

theorem validSend (P : Shelf) (unit u q k p scale : ℕ) (K : PolicyRow)
    (J : Finset Key) (v : Key → ℕ) (old : ℕ → ℕ) :
    (send P unit u q k p scale (gate q K) J v old).valid q := by
  intro s hs
  obtain ⟨e,h,rfl⟩ := mem_image.mp hs
  have keep := (mem_filter.mp h).2.1
  by_contra bad
  simp [gate,bad] at keep

theorem bucketSize {q : ℕ} {Y : Finset Marked} (good : ∀ y ∈ Y,young y=y ∧ Sound y q)
    (w : Arrival → ℕ) (b : Key) (hb : b ∈ (keyList (flights q Y) w).image bucket) :
    b.live ≤ q := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  obtain ⟨⟨y,h,o,m⟩,hp,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
  simp only [mem_sigma,mem_product,mem_range,Nat.lt_succ_iff] at hp
  have ok := (good y hp.1).2
  simp only [Sound,Counts.size,decodeFlight,bucket,Arrival.key,compress] at ok hp ⊢
  omega

theorem step {unit u q d scale : ℕ} (P : Shelf) (k p : ℕ) (K : PolicyRow) (S : State)
    (hu : Width u) (hq : q ≤ 28) (hd : 0 < d) (hi : 0 < scale)
    (hp : 0 < unit) (hs : S.valid q) :
    Below q (push u k q (lanes P unit u) (gate q K) p (S.read q d scale))
      ((advance P unit u q k p d scale (gate q K) S).read q scale scale) := by
  let R := frontBase u q p S
  let Y := S.retained.image young
  let I := flights q Y
  let m := flightMass u q k p d scale S.retained S.fineWeight R
  let J := keyList I m
  let v := pairCost I m
  let B := J.image bucket
  let W := rankBase P unit u p J v
  let tax := issuedMass P unit u p scale scale J v W
  let E := emitted B
  let out := send P unit u q k p scale (gate q K) J v S.fallbackWeight
  have ok : ∀ b ∈ B,bucket b=b := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    simp [bucket]
  have size : ∀ b ∈ B,b.live ≤ q := bucketSize (soundGroups hs) m
  refine mixed P k p (gate q K) S.retained Y S.fineWeight R J B v W
    hu hq hd hi hp hs (fun s h => mem_image_of_mem _ h)
    (fun y _ => Nat.lt_succ_self _) (fun x h => mem_image_of_mem _ h) ?_
    out.retained out.fineWeight (lost (gate q K) p E issue tax)
    (validSend P unit u q k p scale K J v S.fallbackWeight) ?_ ?_ (charges P unit u p) S.fallbackWeight ?_
  · intro b hb z
    cases z
    · exact Nat.lt_succ_of_le (le_max_right ..)
    exact Nat.lt_succ_of_le (le_max_left ..)
  · rw [flightSum]
    exact gatherTwo I J m v scale (flightLegal (soundGroups hs))
      (fun a ha h => mem_image_of_mem _ (mem_filter.mpr ⟨ha,h⟩)) (fun _ _ => le_rfl)
  · rw [posted P unit u p scale scale q (gate q K) J B v W ok size]
    exact fun _ _ => le_rfl
  intro l hl n hn hk j hj t ht
  exact Finset.le_sup (f:=fun r => both P unit u p l n r j) (mem_range.mpr (by omega))

#print axioms step
