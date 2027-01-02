import Uniform2754ChainWarmProofTraceAgeIntake
import Uniform2754ChainWarmProofTraceIntake
import Uniform2754ChainWarmProofTracePacketLink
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
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
section
namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse
open WarmCore.Token (large accumulate)
open _root_.Uniform2754.Small.Packed (limb)


def pair (b : Key) (w : Arrival → ℕ) (n t : ℕ) :=
  accumulate (fun h => w (reconstruct b ⟨n,t,h⟩)) (min t 1+1)

def dot (l : ℕ) (W A : WarmCore.Sheet) :=
  accumulate (fun n => accumulate (fun t => W n t * A n t) (n+1)) (l+1)

theorem dotEq (l : ℕ) (W A : WarmCore.Sheet) :
    dot l W A = ∑ n ∈ range (l+1),∑ t ∈ range (n+1),W n t * A n t := by
  simp only [dot,Fallback.accEq,Fallback.addEq]

theorem regroup (b : Key) (w : Arrival → ℕ) (V : Quote) (z : Bool) (j : ℕ) :
    ∑ x ∈ choices b.live,cost b w V z j x =
      dot b.live (pair b w) (fun n t => V (b.live-n) n t j z) := by
  simp only [choices,cost,sum_sigma,dotEq,pair,Fallback.accEq,Fallback.addEq,sum_mul]

def col (l j : ℕ) (z : Bool) := if z then l+1+j else j

theorem colFit {l j : ℕ} (z : Bool) (hj : j ≤ l) : col l j z < Lane.size l := by
  unfold Lane.size col
  split <;> omega

theorem column {l n j : ℕ} (D : WarmCore.Cube) (t : ℕ) (z : Bool)
    (hn : n ≤ l) (hj : j ≤ l) :
    Narrow.Carry.ceiling D (l-n+n) n t j 0 z = Lane.flat (D l n t) l (col l j z) := by
  cases z
  · simp [Narrow.Carry.ceiling,col,Lane.flat,Lane.single,Nat.sub_add_cancel hn,hj]
  simp [Narrow.Carry.ceiling,col,Lane.flat,Lane.single,Nat.sub_add_cancel hn,show ¬l+1+j ≤ l by omega]

def Fits (D A B : WarmCore.Sheet) (l : ℕ) :=
  ∀ n ≤ l,∀ t ≤ n,A n t = WarmCore.Packet.bound (D n t) l ∧
    B n t = WarmCore.Packet.join (D n t) l

def check (l : ℕ) (W A B : WarmCore.Sheet) (r : ℕ) :=
  decide (dot l W A + 2^500 ≤ large) && WarmCore.Packet.fee l (dot l W B) == r

theorem laneEq (l : ℕ) (W D : WarmCore.Sheet) (r : ℕ) :
    vec r (Lane.size l) (fun j => dot l W (fun n t => Lane.flat (D n t) l j)) =
      dot l W (fun n t => vec r (Lane.size l) (Lane.flat (D n t) l)) := by
  simp only [vec,dotEq,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  rw [sum_comm]

theorem replay {l d : ℕ} (hd : 0 < d) (W D A B : WarmCore.Sheet) (r : ℕ)
    (fits : Fits D A B l) (ok : check l W A B r = true)
    (j : ℕ) (hj : j < Lane.size l) :
    limb large r j = up (dot l W (fun n t => Lane.flat (D n t) l j)) (d*2^500) d := by
  let X := fun j => dot l W (fun n t => Lane.flat (D n t) l j)
  have a : dot l W A = vec 1 (Lane.size l) X := by
    unfold X
    rw [laneEq,dotEq,dotEq]
    apply sum_congr rfl
    intro n hn
    apply sum_congr rfl
    intro t ht
    rw [(fits n (Nat.le_of_lt_succ (mem_range.mp hn)) t (Nat.le_of_lt_succ (mem_range.mp ht))).1,
      Lane.flatEq,one_pow,mul_one]
    rfl
  have b : dot l W B = vec large (Lane.size l) X := by
    unfold X
    rw [laneEq,dotEq,dotEq]
    apply sum_congr rfl
    intro n hn
    apply sum_congr rfl
    intro t ht
    rw [(fits n (Nat.le_of_lt_succ (mem_range.mp hn)) t (Nat.le_of_lt_succ (mem_range.mp ht))).2,
      Lane.flatEq]
    rfl
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,a,b] at ok
  rw [←ok.2,divScale _ _ _ hd (by positivity)]
  exact Lane.roundedFee l X ok.1 j hj

#print axioms replay

theorem issueUpper {q d p : ℕ} (hd : 0 < d)
    (I : Finset Arrival) (w : Arrival → ℕ) (valid : ∀ a ∈ I,a.legal q)
    (W : Arrival → ℕ) (cap : ∀ a ∈ I,w a ≤ W a)
    (D : WarmCore.Cube) (e : Emission) (he : e.2.2 ≤ e.1.live)
    (A B : WarmCore.Sheet) (r : ℕ) (fits : Fits (D e.1.live) A B e.1.live)
    (ok : check e.1.live (pair e.1 W) A B r = true) :
    issuedMass (Fallback.fromBook D) (2^500) p d d (Machine.keyList I w) (Machine.pairCost I w)
      (rankBase (Fallback.fromBook D) (Machine.keyList I w) (Machine.pairCost I w)) e ≤
    limb large r (col e.1.live e.2.2 e.2.1) := by
  rw [paid I w valid _ _ _ _ _ e he,replay hd _ _ _ _ _ fits ok _ (colFit _ he)]
  have ub := directUpper I w valid W cap (Fallback.fromBook D) e
  rw [regroup] at ub
  unfold up
  apply Nat.div_le_div_right
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_right
  refine ub.trans (le_of_eq ?_)
  rw [dotEq,dotEq]
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro t _
  exact congrArg (pair e.1 W n t * ·) (column D t e.2.1 (Nat.le_of_lt_succ (mem_range.mp hn)) he)

#print axioms issueUpper

/-- The retained entries and the rejected mass use the same packed output. Only the
    enumerated cover of buckets is needed, independent of actual state support. -/
def readRate (r : Key → ℕ) (e : Emission) :=
  limb large (r e.1) (col e.1.live e.2.2 e.2.1)

def Paid (K : PolicyRow) (p : ℕ) (r : Key → ℕ) (s : Marked) :=
  if K p s then readRate r (lookupEmission s) else 0

theorem account {q u k p d : ℕ} (hd : 0 < d)
    (I : Finset Arrival) (w : Arrival → ℕ) (valid : ∀ a ∈ I,a.legal q)
    (W : Arrival → ℕ) (cap : ∀ a ∈ I,w a ≤ W a)
    (D : WarmCore.Cube) (A B : WarmCore.Cube) (r : Key → ℕ)
    (K : PolicyRow) (old : ℕ → ℕ) (C : Finset Key)
    (incl : ∀ a ∈ I,0 < w a → bucket a.key ∈ C)
    (fits : ∀ b ∈ C,Fits (D b.live) (A b.live) (B b.live) b.live)
    (ok : ∀ b ∈ C,check b.live (pair b W) (A b.live) (B b.live) (r b) = true) :
    let T := send (Fallback.fromBook D) (2^500) u q k p d K (Machine.keyList I w)
      (Machine.pairCost I w) old
    (∀ s ∈ T.retained, T.fineWeight s ≤ Paid K p r s) ∧
    ∀ j,T.fallbackWeight j ≤ lost K p (emitted C) issue (readRate r) j +
      up (projected q k (charges (Fallback.fromBook D)) old j) (2^500) 1 := by
  intro T
  let J := Machine.keyList I w
  let v := Machine.pairCost I w
  let V := Fallback.fromBook D
  let tax := issuedMass V (2^500) p d d J v (rankBase V J v)
  have okB : ∀ b ∈ J.image bucket,bucket b=b := by
    intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    simp [bucket]
  have sub : emitted (J.image bucket) ⊆ emitted C := by
    intro e he
    obtain ⟨hb,hp⟩ := mem_sigma.mp he
    obtain ⟨a,ha,eq⟩ := mem_image.mp hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_sigma.mpr ⟨eq ▸ incl x (mem_filter.mp hx).1 (mem_filter.mp hx).2,hp⟩
  have upper : ∀ e ∈ emitted (J.image bucket),tax e ≤ readRate r e := by
    intro e he
    obtain ⟨hb,hp⟩ := mem_sigma.mp (sub he)
    exact issueUpper hd I w valid W cap D e
      (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hp).2)) _ _ _ (fits _ hb) (ok _ hb)
  constructor
  · intro s hs
    obtain ⟨e,he,rfl⟩ := mem_image.mp hs
    obtain ⟨h,keep,_⟩ := mem_filter.mp he
    change tax (lookupEmission (issue e)) ≤ _
    rw [Paid,if_pos keep,refund okB e h]
    exact upper e h
  intro j
  apply Nat.add_le_add_right
  unfold lost
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ sub) ?_)
  · exact sum_le_sum fun e h => upper e (mem_filter.mp h).1
  intros
  exact Nat.zero_le _

#print axioms account

open WarmCore.Intake (Samples)

def seed (v : Samples) (a : Arrival) :=
  let y := a.y
  if 1 < y.two then 0 else
  y.two.choose a.tagged * 4^a.tagged *
    ((y.base.two-y.two).choose a.ordinary * 2^a.ordinary) *
      v y.base.lit y.base.one y.base.two y.one y.two a.extra

theorem asEntries (v : Samples) (b : Key) :
    pair b (seed v) = WarmCore.Intake.entries v b.live b.one b.two b.markOne b.markTwo := by
  funext n t
  unfold pair WarmCore.Intake.entries
  apply congrArg (fun f => accumulate f (min t 1+1))
  funext h
  simp only [seed,reconstruct,sourceKey,retrieve,
    WarmCore.Intake.feed,Fallback.combEq,Fallback.chooseEq]
  by_cases e : 1 < b.markTwo+h <;> simp [e]

def sampler (u q p d scale : ℕ) (W : Marked → ℕ) (R : ℕ) : Samples :=
  fun k i g F G m =>
  let y : Marked := ⟨⟨k,i,g,0⟩,F,G,0⟩
  up (limb R (cover u q p W y R) m) (d*(denom u (index p))^(q-y.base.size)) scale

theorem asSeed {q : ℕ} (u p d scale : ℕ) (W : Marked → ℕ) (R : ℕ)
    (a : Arrival) (ha : a.legal q) :
    seed (sampler u q p d scale W R) a = tableMass u q p d scale W R a := by
  have eq := ha.1
  have h := ha.2.1
  have e : ¬ 1 < a.y.two := by unfold Sound at h;omega
  unfold seed sampler tableMass
  dsimp only
  rw [if_neg e]
  change _ * up (limb R (cover u q p W (young a.y) R) a.extra)
      (d*(denom u (index p))^(q-(young a.y).base.size)) scale = _
  rw [eq]

#print axioms asEntries
#print axioms asSeed

open Machine (State)
open Limit (shortList limitedPrice totals extraWeight)

/-- A cover is independent of the actual support. A bucket can be omitted when
    every legal arrival contributing to it has zero upper mass. -/
structure Sized (q cap : ℕ) (b : Key) : Prop where
  same : bucket b = b
  active : b.live ≤ cap
  total : b.live + b.one + b.two ≤ q
  one : b.markOne ≤ min b.one 1
  two : b.markTwo ≤ min b.two 1

theorem sizedFlight {q cap : ℕ} {S : State} (valid : S.valid q) (a : Arrival)
    (ha : a ∈ shortList cap (flights q (S.retained.image young))) :
    Sized q cap (bucket a.key) := by
  obtain ⟨ha,hcap⟩ := mem_filter.mp ha
  obtain ⟨⟨y,h,o,m⟩,hp,rfl⟩ := mem_image.mp ha
  simp only [mem_sigma,mem_product,mem_range,Nat.lt_succ_iff] at hp
  have hs := (Machine.soundGroups valid y hp.1).2
  constructor
  · simp [bucket]
  · exact hcap
  all_goals simp only [bucket,decodeFlight,Arrival.key,compress,Sound,Counts.size] at hs hp ⊢
  all_goals omega

theorem monotoneProject {w u : ℕ → ℕ} {q : ℕ} (k : ℕ) (M : ℕ → ℕ → ℕ → ℕ)
    (h : ∀ l ≤ q,w l ≤ u l) (j : ℕ) :
    projected q k M w j ≤ projected q k M u j := by
  unfold projected
  apply sum_le_sum
  intro l hl
  apply sum_le_sum
  intro a ha
  apply sum_le_sum
  intro b hb
  split
  · exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (h l (Nat.le_of_lt_succ (mem_range.mp hl))))
  exact le_rfl

theorem up_le {x y : ℕ} (h : x ≤ y) (d scale : ℕ) : up x d scale ≤ up y d scale :=
  Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _)

theorem intervalPass (l : ℕ) (W A B : WarmCore.Sheet) (r : ℕ) :
    check l W A B r = true ↔ WarmCore.Intake.pass l W A B r = true := by
  simp only [check,dot,WarmCore.Intake.pass,WarmCore.Intake.dot,Bool.and_eq_true,beq_iff_eq]
  constructor <;> rintro ⟨h,e⟩ <;> exact ⟨decide_eq_true (of_decide_eq_true h),e⟩

theorem supplement {q cap k p unit : ℕ} (V : Quote)
    (S O : State) (K : PolicyRow) (r : Key → ℕ) (C : Finset Key)
    (old total : ℕ → ℕ) (ho : ∀ j ≤ q,S.fallbackWeight j ≤ old j)
    (ht : ∀ j ≤ q,totals S.retained S.fineWeight j ≤ total j)
    (good : (∀ s ∈ O.retained,O.fineWeight s ≤ Paid K p r s) ∧
      ∀ j,O.fallbackWeight j ≤ lost K p (emitted C) issue (readRate r) j +
      up (projected q k (charges V) S.fallbackWeight j) unit 1) :
    let T := Limit.supplement O (extraWeight cap V unit q k S)
    (∀ s ∈ T.retained,T.fineWeight s ≤ Paid K p r s) ∧
    ∀ j,T.fallbackWeight j ≤ lost K p (emitted C) issue (readRate r) j +
      up (projected q k (charges V) old j) unit 1 +
      up (projected q k (limitedPrice cap V) total j) unit 1 := by
  intro T
  refine ⟨good.1,fun j => ?_⟩
  exact Nat.add_le_add ((good.2 j).trans (Nat.add_le_add le_rfl
    (up_le (monotoneProject k (charges V) ho j) _ _)))
    (up_le (monotoneProject k (limitedPrice cap V) ht j) _ _)

theorem step {q u cap k p d R : ℕ} (hd : 0 < d)
    (hq : q ≤ 28) (hh : denom u (index p) + numer u (index p) ≤ 4096)
    (S : State) (valid : S.valid q) (W : Marked → ℕ)
    (hw : ∀ s ∈ S.retained,S.fineWeight s ≤ W s)
    (old total : ℕ → ℕ) (ho : ∀ j ≤ q,S.fallbackWeight j ≤ old j)
    (ht : ∀ j ≤ q,totals S.retained S.fineWeight j ≤ total j)
    (fit : ∀ y,young y=y → Sound y q → cover u q p W y 1 < R)
    (v : Samples) (hs : seed (sampler u q p d d W R) = seed v)
    (D A B : WarmCore.Cube) (r : Key → ℕ)
    (K : PolicyRow) (C : Finset Key)
    (incl : ∀ a : Arrival,a.legal q → Sized q cap (bucket a.key) →
      0 < seed v a → bucket a.key ∈ C)
    (fits : ∀ b ∈ C,Fits (D b.live) (A b.live) (B b.live) b.live)
    (ok : ∀ b ∈ C,WarmCore.Intake.pass b.live
      (WarmCore.Intake.entries v b.live b.one b.two b.markOne b.markTwo)
      (A b.live) (B b.live) (r b) = true) :
    let V := Fallback.fromBook D
    let T := Limit.advance cap V (2^500) u q k p d K S
    (∀ s ∈ T.retained,T.fineWeight s ≤ Paid K p r s) ∧
    ∀ j,T.fallbackWeight j ≤ lost K p (emitted C) issue (readRate r) j +
      up (projected q k (charges V) old j) (2^500) 1 +
      up (projected q k (limitedPrice cap V) total j) (2^500) 1 := by
  intro V T
  let I := shortList cap (flights q (S.retained.image young))
  let w := flightMass u q k p d d S.retained S.fineWeight (Machine.frontBase u q p S)
  have legal : ∀ a ∈ I,a.legal q :=
    fun a h => flightLegal (Machine.soundGroups valid) a (mem_filter.mp h).1
  have upper : ∀ a ∈ I,w a ≤ seed v a := by
    intro a h
    have t := legal a h
    rw [←hs,asSeed _ _ _ _ _ _ _ t]
    exact tableUpper S W hq hh valid hw k d d a t (fit a.y t.1 t.2.1)
  dsimp only [T,Limit.advance]
  apply supplement (cap:=cap) V S _ K r C old total ho ht
  apply account (u:=u) (k:=k) (p:=p) hd I w legal (seed v) upper D A B r K S.fallbackWeight C
    (fun a h m => incl a (legal a h) (sizedFlight valid a h) (lt_of_lt_of_le m (upper a h))) fits
  intro b hb
  rw [asEntries,intervalPass]
  exact ok b hb
end Inverse
end Direct
end RoundedRates
end Forward
end

namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse
open WarmCore.Token (large accumulate)
open WarmCore.Intake (Occupancy Bank)
set_option exponentiation.threshold 65536

def occ (W : Marked → ℕ) : Occupancy := fun k i g c F G C => W ⟨⟨k,i,g,c⟩,F,G,C⟩
def bank (r : Key → ℕ) : Bank := fun l i g F G => r ⟨l,0,0,i,g,F,G⟩

theorem readEq (r : Key → ℕ) (k i g c F G C : ℕ) :
    WarmCore.Intake.read (bank r) k i g c F G C =
      readRate r (lookupEmission ⟨⟨k,i,g,c⟩,F,G,C⟩) := by
  simp only [WarmCore.Intake.read,bank,readRate,col,lookupEmission,parent,shiftEq,decide_eq_true_eq]
  by_cases hf : F=1 <;> simp [hf,large]

theorem packedAge (W : Marked → ℕ) (u q p R k i g F G : ℕ) :
    cover u q p W ⟨⟨k,i,g,0⟩,F,G,0⟩ R =
    WarmCore.Intake.foldAge (occ W) q (denom u (index p)) (numer u (index p)) R k i g F G := by
  rw [coverEq]
  simp only [ages,sum_sigma,extend,ageWord,Counts.size,WarmCore.Intake.foldAge,occ,
    Fallback.accEq,Fallback.addEq,Nat.add_zero]

theorem cellEq (W : Marked → ℕ) (u q p d : ℕ) (hd : 0<d)
    (ha : 0 < denom u (index p)) :
    sampler u q p d d W large =
    WarmCore.Intake.cells (occ W) q (denom u (index p)) (numer u (index p)) := by
  funext k i g F G m
  unfold sampler WarmCore.Intake.cells
  dsimp only
  rw [packedAge,divScale _ _ _ hd (pow_pos ha _),shiftEq]
  simp only [large,Counts.size,Nat.add_zero]

theorem checkEntry (q cap : ℕ) (b : Key) (hb : Sized q cap b)
    (W : Marked → ℕ) (u p d : ℕ) (hd : 0<d) (ha : 0 < denom u (index p))
    (A B : WarmCore.Cube) (r : Key → ℕ)
    (ok : WarmCore.Intake.row
      (WarmCore.Intake.cells (occ W) q (denom u (index p)) (numer u (index p)))
      A B (bank r) b.live b.one b.two b.markOne b.markTwo = true) :
    WarmCore.Intake.pass b.live
      (WarmCore.Intake.entries (sampler u q p d d W large) b.live b.one b.two b.markOne b.markTwo)
      (A b.live) (B b.live) (r b) = true := by
  have a := hb.same
  rcases b with ⟨l,n,t,i,g,F,G⟩
  simp only [bucket,Key.mk.injEq] at a
  obtain ⟨_,rfl,rfl,_⟩ := a
  rw [cellEq W u q p d hd ha]
  exact ok
end Inverse
end Direct
end RoundedRates
end Forward
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
