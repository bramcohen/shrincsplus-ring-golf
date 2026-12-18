import Uniform2754ChainPrefixProofFineCost
import Uniform2754ChainOrderedProofNative36
import Uniform2754ChainOrderedProofNativeGroup
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000

open Reentry.Uniform2754.HighSource.LateCount.Full
open Reentry.Uniform2754.HighSource.Return.OrbitBill
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
namespace Census
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


open Reentry.Uniform2754.HighSource
open Reentry.Paired Reentry.Paired.Forest

open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket atTime free live)


open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest (LivePacket)
local notation "creditS" => Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.credit


variable {b : Fin 11} {c : ℕ} {p : Fin 44} {m : Fin 9} {K : Type} [DecidableEq K]


def quotation (k : Fin 3) (p : Fin 44) (s r : ℕ) (tag : Paired.Status → K) (g : Fin n → Paired.Status) :=
  amount k p s r tag (groups tag g)

theorem paidEarly (lo : 32 ≤ p.val) (hi : p.val < 36) (eq : 4*b.val+c=p.val) (hc : c<4)
    (ord : ordered p m) (tag : Paired.Status → K) :
    Reentry.Paired.Forest.Single.Native.Paid k n b c
      (completeClass p.val (span p.val) (span_le p.val) m) (quotation k p 36 (m.val+3) tag) := by
  intro z s A T M g d inner packet sub
  rw [eq] at packet ⊢
  rw [show b.val+1=9 by omega]
  refine Eighth.physicalPaid lo hi ord s packet sub (amountNN ..) ?_
  intro x pre
  rw [at36Eq,←earlyLine p hi]
  exact amountLe p 36 (m.val+3) tag packet pre (by simp)
#print axioms paidEarly

theorem paidMiddle (lo : 36 ≤ p.val) (hi : p.val < 40) (eq : 4*b.val+c=p.val) (hc : c<4)
    (ord : ordered p m) (tag : Paired.Status → K) :
    Reentry.Paired.Forest.Single.Native.Paid k n b c
      (completeClass p.val (span p.val) (span_le p.val) m) (quotation k p 40 (m.val+3) tag) := by
  intro z s A T M g d inner packet sub
  rw [eq] at packet ⊢
  rw [show b.val+1=10 by omega]
  refine Fourth.physicalPaid lo hi ord s packet sub (amountNN ..) ?_
  intro x pre
  rw [at40Eq,←middleLine p lo hi]
  exact amountLe p 40 (m.val+3) tag packet pre (by simp)
#print axioms paidMiddle

def lastBill (k : Fin 3) (p : Fin 44) (tag : Paired.Status → K) (g : Fin n → Paired.Status) :=
  ∑ r ∈ Icc 3 n,quotation k p 44 r tag g

theorem lastNonneg (k : Fin 3) (p : Fin 44) (tag : Paired.Status → K) (g : Fin n → Paired.Status) :
    0≤lastBill k p tag g := sum_nonneg fun _ _ => amountNN ..

theorem paidLate (lo : 40 ≤ p.val) (eq : 4*b.val+c=p.val)
    (tag : Paired.Status → K) :
    Reentry.Paired.Forest.Single.Native.Paid k n b c (deepAt p.val) (lastBill k p tag) := by
  intro z s A T M g d inner packet sub
  rw [eq] at packet ⊢
  refine Close.physicalPaid lo _ s packet sub (lastNonneg ..) ?_
  intro x pre
  rw [Close.allBaskets,lastBill,mul_sum]
  refine sum_le_sum fun r _ => ?_
  rw [at44Eq,←lateLine p lo]
  exact amountLe p 44 r tag packet pre (by simp)
#print axioms paidLate

def terms (p : Fin 44) := univ.filter (ordered p)
def classEvent (p : Fin 44) (m : Fin 9) :=
  completeClass p.val (span p.val) (span_le p.val) m
def unionEvent (p : Fin 44) : Occurrence :=
  fun k n a x => ∃ m∈terms p, classEvent p m k n a x

theorem unionInd (p : Fin 44) (k : Fin 3) (n : ℕ) (a : Bucket n) (x : Ticket) :
    Masks.ind (unionEvent p k n a x) = ∑ m∈terms p, Masks.ind (classEvent p m k n a x) := by
  by_cases h : whole p.val (span p.val) k n a x
  · simp [unionEvent,classEvent,completeClass,Masks.ind,h]
  simp [unionEvent,classEvent,completeClass,Masks.ind,h]

theorem unionCost (p : Fin 44) (k : Fin 3) (i : Fin 28) :
    Late.direct p k i = scale k i * occurrenceCost (unionEvent p) k (i.val+1) := by
  unfold Late.direct Late.part
  rw [←sum_filter]
  unfold occurrenceCost
  simp only [unionInd,Reentry.Partial.sumAvg8,mul_sum]
  rfl

open Reentry.Paired.Cut
theorem fixedUnion (p : Fin 44) (B : ℕ) (z : Core k) (r : Ranks (Fin n)) (a : Fin n → Core k) :
    fixedCell p.val B z r (unionEvent p) a =
      ∑ m∈terms p,fixedCell p.val B z r (classEvent p m) a := by
  have e (P : Occurrence) : fixedCell p.val B z r P a = avg (fun s =>
      avg fun y => Paired.Cut.observedAt k n P (patchCore (p.val+1) z y) a (Paired.Forest.clamp B r s)) := by
    rw [fixedCell,enterEq,show Masks.ind (priorDuty z B false a)=1 by simp [Masks.ind,priorDuty],one_mul]
  simp only [e,Paired.Cut.observedAt,Paired.Cut.event,unionInd,Reentry.Partial.sumAvg8]

def totalBill (k : Fin 3) (p : Fin 44) (tag : Paired.Status → K) (g : Fin n → Paired.Status) :=
  if p.val<40 then ∑ m∈terms p,quotation k p (if p.val<36 then 36 else 40) (m.val+3) tag g
  else lastBill k p tag g
def activeEvent (p : Fin 44) := if p.val<40 then unionEvent p else deepAt p.val

theorem positiveTotal (k : Fin 3) (p : Fin 44) (tag : Paired.Status → K) (g : Fin n → Paired.Status) :
    0 ≤ totalBill k p tag g := by
  unfold totalBill
  split
  · exact sum_nonneg fun _ _ => amountNN ..
  exact lastNonneg ..

theorem deepTotal (eq : 4*b.val+c=p.val) (a : Bucket n) (x : Ticket) (e : activeEvent p k n a x) :
    deepAt (4*b.val+c) k n a x := by
  rw [eq]
  unfold activeEvent at e
  split at e
  · obtain ⟨m,_,u⟩ := e
    exact u.1.1
  exact e

theorem coveredTotal (lo : 32 ≤ p.val) (eq : 4*b.val+c=p.val) (hc : c<4)
    (tag : Paired.Status → K) :
    Reentry.Paired.Forest.Single.Native.Paid k n b c (activeEvent p) (totalBill k p tag) := by
  by_cases h : p.val<40
  · intro z r A T M g d inner packet sub
    simp only [activeEvent,totalBill,h,if_true]
    have swap (x : Fin n → Core k) : fixedCell (4*b.val+c) (b.val+1) z r (unionEvent p) x =
        ∑ m∈terms p, fixedCell (4*b.val+c) (b.val+1) z r (classEvent p m) x := by
      rw [eq]
      exact fixedUnion .. 
    simp_rw [swap]
    rw [sum_comm,mul_sum]
    apply sum_le_sum
    intro m hm
    have ord := (mem_filter.mp hm).2
    by_cases early : p.val<36
    · rw [if_pos early]
      exact paidEarly lo early eq hc ord tag z r A T M g d inner packet sub
    rw [if_neg early]
    exact paidMiddle (by omega) h eq hc ord tag z r A T M g d inner packet sub
  intro z r A T M g d inner packet sub
  simp only [activeEvent,totalBill,h,if_false]
  exact paidLate (k:=k) (n:=n) (by omega : 40≤p.val) eq tag z r A T M g d inner packet sub

theorem directTotal (p : Fin 44) (k : Fin 3) (i : Fin 28) :
    Late.direct p k i = scale k i * occurrenceCost (activeEvent p) k (i.val+1) := by
  unfold activeEvent
  split
  · exact unionCost ..
  rw [←Late.last p k i (by omega),Late.cell,scale]
  ring
#print axioms coveredTotal
#print axioms directTotal

open Reentry.Paired.Forest.Single
open Reentry.Paired.Forest.Single.Prefix
theorem pricedTotal (p : Fin 44) (k : Fin 3) (i : Fin 28)
    (lo : 32 ≤ p.val) (eq : 4*b.val+c=p.val) (hc : c<4) (tag : Paired.Status → K)
    (Q : ℕ → Scalar)
    (rows : Mixed.Fine.GridRows (Event.width k) (i.val+1) b Q)
    (last : ∀ a e (g : Fin (i.val+1) → Paired.Status) w, Mixed.Tracks b.val g w →
      Native.last b c (Event.width k) (totalBill k p tag) a e g ≤ Q b.val a e w) :
    Late.direct p k i ≤ scale k i * (Load.unitCap k * starting (Event.width k) (i.val+1) false (Q 0)) := by
  rw [directTotal]
  refine mul_le_mul_of_nonneg_left ?_ (by unfold scale Load.commonPrice Load.common;positivity)
  exact Mixed.Fine.nativeCost (Nat.succ_pos _) hc (deepTotal eq) (totalBill k p tag)
    (positiveTotal k p tag) (coveredTotal lo eq hc tag) Q rows last
#print axioms pricedTotal
end Census
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
