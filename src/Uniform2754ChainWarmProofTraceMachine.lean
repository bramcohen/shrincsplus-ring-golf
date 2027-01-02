import Uniform2754ChainWarmProofTraceEmit
import Uniform2754ChainWarmProofTraceSeed
import Uniform2754ChainWarmProofTraceGroups
import Uniform2754ChainWarmProofTrace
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

/-- Every width and first-position pair provides an initial table, seven
    propagation inequalities and an upper bound at the terminal. -/
structure Receipts (unit : ℕ) (i : Fin 28) (K : Local) (cost : Fin 3 → Fin 4 → ℚ) where
  rows : Fin 3 → Fin 4 → ℕ → SumAt Row
  start : ∀ a d, Below (i.val+1) (seed (Event.width a) (i.val+1) (K a d)) (rows a d 7)
  steps : ∀ a d p, p < 7 → Below (i.val+1)
    (push (Event.width a) 26 (i.val+1) (lanes shelf unit (Event.width a))
      (K a d) p (rows a d (p+1))) (rows a d p)
  finish : ∀ a d, rows a d 0
    (eval (Event.width a) 26 (i.val+1) d (lanes shelf unit (Event.width a))
      (finalLane HistU16B8N1.catalogue unit) sharedRaw.expand (K a d) 0) ≤ cost a d

def totalPrice (i : Fin 28) (cost : Fin 3 → Fin 4 → ℚ) :=
  (∑ a,Load.commonPrice a i * ∑ d,Load.unitCap a * cost a d) * 10^6

theorem Receipts.bound {unit : ℕ} {i : Fin 28} {K : Local} {cost : Fin 3 → Fin 4 → ℚ}
    (r : Receipts unit i K cost) (hu : 0 < unit) (hi : 3 ≤ i.val+1) :
    localCharge unit i K ≤ totalPrice i cost := by
  rw [invoiceExact _ _ hi]
  unfold invoice totalPrice
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
  apply sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _ (Load.capPos a)
  exact (traceBound d sharedRaw.expand (K a d)
    (ledger allRanks HistU16B8N1.checked hu (Event.width a) (i.val+1) (by omega))
    (r.rows a d) (r.start a d) (r.steps a d)).trans (r.finish a d)

theorem Receipts.witness {unit : ℕ} {i : Fin 28} {K : Local} {cost : Fin 3 → Fin 4 → ℚ}
    (r : Receipts unit i K cost) (hu : 0 < unit) (hi : 3 ≤ i.val+1)
    {z : ℚ} (check : totalPrice i cost ≤ z) : Witness unit i z :=
  ⟨K,(r.bound hu hi).trans check⟩
end Forward
end

section
section
namespace Forward

structure Arrival where
  y : Marked
  tagged : ℕ
  ordinary : ℕ
  extra : ℕ
  deriving DecidableEq

def Arrival.key (a : Arrival) : Key :=
  compress a.y (a.tagged + a.ordinary + a.extra) (a.tagged + a.ordinary) a.tagged

def Arrival.legal (a : Arrival) (q : ℕ) :=
  young a.y = a.y ∧ Sound a.y q ∧ a.tagged ≤ a.y.two ∧
  a.ordinary ≤ a.y.base.two - a.y.two

def retrieve (b : Key) (h : ℕ) : Arrival :=
  ⟨⟨⟨b.live,b.one,b.two+b.late,0⟩,b.markOne,b.markTwo+h,0⟩,h,b.late-h,b.arrivals-b.late⟩

theorem Arrival.restore {q : ℕ} {a : Arrival} (ha : a.legal q) :
    retrieve a.key a.tagged = a ∧ a.tagged ≤ 1 := by
  rcases a with ⟨⟨⟨l,i,j,c⟩,x,y,z⟩,h,o,e⟩
  simp only [Arrival.legal,young,Sound,Counts.size,Marked.mk.injEq,Counts.mk.injEq] at ha
  have a₁ : j - (h + o) + (h + o) = j := by omega
  have a₂ : y - h + h = y := by omega
  have a₃ : c = 0 := by omega
  have a₄ : z = 0 := by omega
  constructor
  · simp [retrieve,Arrival.key,compress,a₁,a₂,a₃,a₄]
  change h ≤ 1
  omega

/-- No compressed key can have more than two different contributors. -/
theorem atMostTwo {q : ℕ} (I : Finset Arrival) (valid : ∀ a ∈ I,a.legal q)
    (w : Arrival → ℕ) (b : Key) :
    ∑ a ∈ I.filter (fun a => a.key=b), w a ≤
      (if retrieve b 0 ∈ I ∧ (retrieve b 0).key=b then w (retrieve b 0) else 0) +
      (if retrieve b 1 ∈ I ∧ (retrieve b 1).key=b then w (retrieve b 1) else 0) := by
  let f := fun a => if a ∈ I ∧ a.key=b then w a else 0
  have neq : retrieve b 0 ≠ retrieve b 1 := fun e =>
    Nat.zero_ne_one (congrArg Arrival.tagged e)
  calc
    _ = ∑ a ∈ I.filter (fun a => a.key=b), f a := by
      apply sum_congr rfl
      intro a ha
      exact (if_pos (mem_filter.mp ha)).symm
    _ ≤ ∑ a ∈ ({retrieve b 0,retrieve b 1}:Finset Arrival),f a := by
      apply sum_le_sum_of_subset_of_nonneg _ (by intros;exact Nat.zero_le _)
      intro a ha
      obtain ⟨hi,rfl⟩ := mem_filter.mp ha
      obtain ⟨e,h⟩ := Arrival.restore (valid a hi)
      simp only [mem_insert,mem_singleton]
      rcases show a.tagged=0 ∨ a.tagged=1 by omega with h|h <;> rw [h] at e
      · exact Or.inl e.symm
      exact Or.inr e.symm
    _ = _ := by rw [sum_insert (by simpa using neq),sum_singleton]

#print axioms atMostTwo

theorem gatherTwo {q : ℕ} (I : Finset Arrival) (J : Finset Key)
    (w : Arrival → ℕ) (v : Key → ℕ) (den : ℕ)
    (valid : ∀ a ∈ I,a.legal q)
    (cover : ∀ a ∈ I,0 < w a → a.key ∈ J)
    (total : ∀ b ∈ J, (if retrieve b 0 ∈ I ∧ (retrieve b 0).key=b then w (retrieve b 0) else 0) +
      (if retrieve b 1 ∈ I ∧ (retrieve b 1).key=b then w (retrieve b 1) else 0) ≤ v b) :
    Dominates (fun f : Slot → ℚ => ∑ a ∈ I,(w a:ℚ)/den * f (.inl a.key))
      (keyMass J v den) := by
  intro f nn
  exact gather I J Arrival.key w v den cover
    (fun b hb => (atMostTwo I valid w b).trans (total b hb))
    (fun b => f (.inl b)) (fun b => nn _)
end Forward
end

namespace Forward
open _root_.Uniform2754.Small.Packed (limb)

abbrev Flight := Σ _s : Marked, ℕ × ℕ × ℕ

def decodeFlight (x : Flight) : Arrival :=
  ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩

def flights (q : ℕ) (Y : Finset Marked) : Finset Arrival :=
  (Y.sigma fun y => range (y.two+1) ×ˢ range (y.base.two-y.two+1) ×ˢ
    range (q-y.base.size+1)).image decodeFlight

theorem flightLegal {q : ℕ} {Y : Finset Marked} (e : ∀ y ∈ Y,young y=y ∧ Sound y q)
    (a : Arrival) (ha : a ∈ flights q Y) : a.legal q := by
  obtain ⟨⟨y,h,o,m⟩,hp,rfl⟩ := mem_image.mp ha
  simp only [mem_sigma,mem_product,mem_range,Nat.lt_succ_iff] at hp
  exact ⟨(e y hp.1).1,(e y hp.1).2,hp.2.1,hp.2.2.1⟩

def flightMass (u q k p d scale : ℕ) (I : Finset Marked) (w R : Marked → ℕ)
    (x : Arrival) :=
  let y := x.y
  let r := q-y.base.size
  let a := denom u (index p)
  let hits := I.filter (fun v => young v = y)
  let data := ageTotal (R y) a (numer u (index p)) q hits w
  if x.tagged+x.ordinary+x.extra < k then
    y.two.choose x.tagged * 4^x.tagged *
      ((y.base.two-y.two).choose x.ordinary * 2^x.ordinary) *
      up (limb (R y) data x.extra) (d*a^r) scale
  else 0

theorem flightSum (u q k p d scale : ℕ) (I Y : Finset Marked) (w R : Marked → ℕ) :
    fromYoung u q k p d scale I Y w R =
      (fun f : Slot → ℚ => ∑ a ∈ flights q Y,
       (flightMass u q k p d scale I w R a:ℚ)/scale * f (.inl a.key)) := by
  have inj : Function.Injective decodeFlight := by
    let rev : Arrival → Flight := fun a => ⟨a.y,a.tagged,a.ordinary,a.extra⟩
    exact (show Function.LeftInverse rev decodeFlight from fun x => by rcases x with ⟨y,h,o,m⟩;rfl).injective
  funext f
  unfold fromYoung flights
  rw [sum_image inj.injOn,sum_sigma]
  apply sum_congr rfl
  intro y hy
  simp only [sum_product,dualScan,scan,rounded,mul_sum,Cohorts.unit]
  iterate 3
    apply sum_congr rfl
    intro i _
  simp only [decodeFlight]
  simp only [Arrival.key,flightMass]
  split
  · rename_i hk
    try erw [if_pos hk]
    push_cast
    ring
  rename_i hk
  try erw [if_neg hk]
  simp
end Forward
end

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
end Machine
end Forward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
