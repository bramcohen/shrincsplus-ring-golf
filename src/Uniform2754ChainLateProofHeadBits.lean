import Uniform2754ChainLateProofLabelPrice
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

open PhysicalRanks

abbrev FirstBits (k : Fin 3) (r : ℕ) := Fin (Event.width k) × Bits r

def cutBits {r : ℕ} (k : Fin 3) (h : r ≤ 44) : Core k ≃ FirstBits k r × Bits (44-r) :=
  Equiv.ofBijective (fun (z : Core k) => ((z.1,fun (i : Fin r) => z.2 ⟨i.val,by omega⟩),
    fun (i : Fin (44-r)) => z.2 ⟨r+i.val,by omega⟩))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro x y e
      have d := congrArg Prod.fst e
      have tail := congrArg Prod.snd e
      apply Prod.ext
      · have p := congrArg Prod.fst d
        exact p
      funext i
      by_cases lt : i.val < r
      · exact congrFun (congrArg Prod.snd d) ⟨i.val,lt⟩
      · have t := congrFun tail (⟨i.val-r,by omega⟩ : Fin (44-r))
        change x.2 ⟨r+(i.val-r),by omega⟩ = y.2 ⟨r+(i.val-r),by omega⟩ at t
        rwa [show (⟨r+(i.val-r),by omega⟩ : Fin 44) = i by ext;simp;omega] at t,
      by
        simp only [FirstBits,Fintype.card_prod,Fintype.card_fin,bitCount]
        rw [mul_assoc,←pow_add,Nat.add_sub_of_le h]⟩)

def headOf {r : ℕ} (k : Fin 3) (h : r ≤ 44) (x : Ticket) :=
  (cutBits k h (draw k x).1).1

theorem headMean {r : ℕ} (k : Fin 3) (h : r ≤ 44) (f : FirstBits k r → ℚ) :
    avg (fun x => f (headOf k h x)) = avg f := by
  let : ∀ b : Fin 11, Nonempty (Fin (Paths.radix b.val)) :=
    fun b => ⟨⟨0,(Paths.limits b.val).1⟩⟩
  let : Nonempty (Event.Other k) := ⟨(draw k (Classical.arbitrary Ticket)).2.2.2⟩
  let : Nonempty Column := ⟨(draw k (Classical.arbitrary Ticket)).2.2.1⟩
  unfold headOf
  rw [avgCongr (draw k)]
  simp only [Equiv.apply_symm_apply]
  rw [meanFirst (fun z => f (cutBits k h z).1),avgCongr (cutBits k h)]
  simp only [Equiv.apply_symm_apply]
  exact meanFirst f

#print axioms headMean
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
open Finset Contacts Batch Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open LateCount LateCount.Full
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

set_option maxRecDepth 12000
local instance : DecidableEq LateCount.Full.TraceLabel := Classical.typeDecidableEq _
def countPriceByLabel (j : Fin 44) (k : Fin 3) (i : Fin 28)
    (p : LateCount.Full.Profile) :=
  Load.unitCap k * avg (fun x =>
    ∑ h ∈ LateCount.Full.bins (i.val+1) (LateCount.Full.Label k j.val),
      groupPrice (i.val+1) p h * multinomialWeight (i.val+1) h (labelRate k j.val x))

theorem groupedCell (j : Fin 44) (k : Fin 3) (i : Fin 28) (hj : 32 ≤ j.val) :
    cell j k i ≤ direct j k i +
      (if needsProjection j i then profileBill j k i (countPriceByLabel j k i) else 0) +
      (if j.val < 34 then incomplete j k i else 0) :=
  fromProfiles j k i hj _ (fun _ p _ => groupedCensus k (Nat.succ_pos i.val) j.isLt p)

#print axioms groupedCell
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


set_option maxRecDepth 12000
local instance : DecidableEq TraceLabel := Classical.typeDecidableEq _
def hasLabel (x y : Ticket) (v : Label k j) :=
  v.val.stop ∈ choicesAt k x y j ∧ labelCode k j x y v.val.stop = v

theorem multiplicityOne (x y : Ticket) (v : Label k j) :
    wordMultiplicity k x j (labelCode k j x) v y =
      if hasLabel x y v then 1 else 0 := by
  let S := (choicesAt k x y j).filter (fun r => labelCode k j x y r = v)
  have uniq : ∀ r ∈ S, r = v.val.stop := by
    intro r hr
    obtain ⟨m,e⟩ := mem_filter.mp hr
    have le := mem_range.mp (mem_filter.mp m).1
    rw [← e]
    change r = r%(j+2)
    exact (Nat.mod_eq_of_lt le).symm
  have mem : v.val.stop ∈ S ↔ hasLabel x y v := mem_filter
  change (S.card : ℚ) = _
  split
  · rename_i h
    have eq : S = {v.val.stop} := by
      ext r
      rw [mem_singleton]
      exact ⟨uniq r,fun e => by rw [e];exact mem.mpr h⟩
    simp [eq]
  · rename_i h
    have eq : S = ∅ := eq_empty_of_forall_notMem fun r m =>
      h (mem.mp (by rw [← uniq r m]; exact m))
    simp [eq]

theorem indicatorCard {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] :
    (∑ a, if p a then (1:ℚ) else 0) = ((univ.filter p).card : ℚ) := by
  rw [← sum_filter]
  simp

theorem countRate (x : Ticket) (v : Label k j) :
    labelRate k j x v =
    ((univ.filter (fun y => hasLabel x y v)).card : ℚ) / Fintype.card Ticket := by
  unfold labelRate avg
  rw [show wordMultiplicity k x j (labelCode k j x) v = (fun y => if hasLabel x y v then 1 else 0) from funext (fun y => multiplicityOne x y v)]
  rw [indicatorCard]

#print axioms countRate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Paired Reentry.Paired.Forest Paths

structure SamePrefix (k : Fin 3) (y z : Ticket) (r : ℕ) : Prop where
  pos : ∀ t, t ≤ r → (Event.path k y).site t = (Event.path k z).site t
  bit : ∀ t, t < r → (Event.path k y).dir t = (Event.path k z).dir t

variable {y z : Ticket} {r : ℕ}

theorem directPrefix (a : SamePrefix k y z r) (x : Ticket) (t : ℕ) (lt : t < r) (u : Bool) :
    directObservation (Event.path k x) (Event.path k y) t u =
    directObservation (Event.path k x) (Event.path k z) t u := by
  unfold directObservation
  rw [a.pos _ lt,a.pos t lt.le,a.bit _ lt]

theorem signalPrefix (a : SamePrefix k y z r) (x : Ticket) :
    signal k x y r = signal k x z r := by
  funext t
  by_cases e : t<r
  · simp only [signal,together,directPrefix a x t e,a.pos t e.le,a.pos (t+1) e]
    repeat' first | rfl | exact Subsingleton.elim _ _ | congr 1
  · by_cases m : r=t+1
    · omega
    simp [signal,e,m]

theorem cutPrefix (a : SamePrefix k y z r) (x : Ticket) :
    cutEvent k x y r = cutEvent k x z r := by
  funext t
  by_cases e : t<r
  · simp only [cutEvent,if_pos e,Reentry.event,a.pos t e.le,a.bit t e]
  · simp [cutEvent,e]

theorem pickSame {D : Type} {p q : D → Prop} (m : ∃ v, p v) (m' : ∃ v, q v)
    (e : p=q) : m.choose = m'.choose := by subst q; rfl

theorem labelPrefix (a : SamePrefix k y z r) (x : Ticket) (j : ℕ) :
    labelAt k j x y r = labelAt k j x z r := by
  have same : together k x y r = together k x z r := by
    unfold together
    rw [a.pos r le_rfl]
  have fee : rawFactor k x y j r = rawFactor k x z j r := by
    simp only [rawFactor,same,face,a.pos r le_rfl]
    rfl
  unfold labelAt
  rw [fee,signalPrefix a x]
  congr 1
  funext b
  split
  · rename_i hy
    have hz : r < j+1 → ¬together k x z r := same ▸ hy
    rw [dif_pos hz]
    apply congrArg Choice.plain
    apply pickSame
    simp only [cutPrefix a x]
  · rename_i hy
    rw [dif_neg (show ¬(r < j+1 → ¬together k x z r) from same ▸ hy)]

theorem singlePrefix (a : SamePrefix k y z r) (x : Ticket) (j : ℕ) :
    singleEnd k x y j r ↔ singleEnd k x z j r := by
  by_cases u : r=0
  · subst r; simp [singleEnd,together,a.pos 0 le_rfl]
  · have e : r-1<r := by omega
    simp only [singleEnd,together,a.pos r le_rfl,a.pos (r-1) e.le,directPrefix a x (r-1) e]

#print axioms labelPrefix
#print axioms singlePrefix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


set_option maxRecDepth 12000
local instance : DecidableEq TraceLabel := Classical.typeDecidableEq _
theorem sameHead {r : ℕ} (h : r ≤ 44) {y z : Ticket}
    (m : headOf k h y = headOf k h z) : SamePrefix k y z r := by
  have bit (t) (lt : t < r) : (Event.path k y).dir t = (Event.path k z).dir t :=
    congrFun (congrArg Prod.snd m) ⟨t,lt⟩
  refine ⟨?_,bit⟩
  intro t le
  induction t with
  | zero =>
    apply Fin.ext
    have eq := congrArg Fin.val (congrArg Prod.fst m)
    exact eq
  | succ t ih =>
    rw [Path.follows,Path.follows,ih (by omega),bit t le]

def liftHead {r : ℕ} (k : Fin 3) (h : r ≤ 44) (w : FirstBits k r) : Ticket :=
  (draw k).symm ((cutBits k h).symm (w,fun _ => false),
    (draw k (Classical.arbitrary Ticket)).2)

theorem liftEq {r : ℕ} (k : Fin 3) (h : r ≤ 44) (w : FirstBits k r) :
    headOf k h (liftHead k h w) = w := by
  simp [headOf,liftHead]

theorem imageAll {A B : Type} [Fintype A] [DecidableEq B] (f : A → B)
    (p : B → Prop) (m : ∀ a, p (f a)) (v : ↥(univ.image f)) : p v.val := by
  obtain ⟨a,_,e⟩ := mem_image.mp v.property
  rw [←e]
  exact m a

theorem stopLe (v : Label k j) : v.val.stop < j+2 :=
  imageAll (fun z : Ticket × Ticket × Fin (j+2) => labelAt k j z.1 z.2.1 z.2.2.val)
    (fun l => l.stop < j+2) (fun z => z.2.2.isLt) v

theorem prefixRate (x : Ticket) (v : Label k j) (h : v.val.stop ≤ 44) :
    labelRate k j x v = avg (fun w : FirstBits k v.val.stop =>
      if hasLabel x (liftHead k h w) v then (1:ℚ) else 0) := by
  rw [← headMean k h]
  unfold labelRate
  apply congrArg avg
  funext y
  refine (multiplicityOne x y v).trans ?_
  have same := sameHead h (liftEq k h (headOf k h y)).symm
  have eq : labelCode k j x y v.val.stop =
      labelCode k j x (liftHead k h (headOf k h y)) v.val.stop := by
    apply Subtype.ext
    simp only [labelCode,imageCode,Nat.mod_eq_of_lt (stopLe v),labelPrefix same x j]
  simp only [hasLabel,choicesAt,mem_filter,singlePrefix same x j,eq]

#print axioms prefixRate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
