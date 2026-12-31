import Uniform2754WarmNumerals
import Uniform2754ChainWarmProofFiveGuards
import Uniform2754ChainWarmProofRows
import Uniform2754ChainWarmProofMenuPack
import Uniform2754ChainWarmProofPrune
import Uniform2754ChainWarmProofMenu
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
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace FiveTightPool
open PhysicalSum.ChainRim.PackedRow.MenuDP.BatchMenu
abbrev upF := FivePool.upF
def Front (d : Fin 4) (m : Mask) : Prop :=
  ∀ c a h : Fin 6, h.val ≤ a.val → frontRow 5 d c.val m false a.val h.val ≤ upF m.card a.val h.val

def Rear (l : ℕ) (m : Mask) : Prop :=
  ∀ s : Fin 4, ∀ e j : Fin 6, s.val ≤ e.val → j.val ≤ e.val →
    backRow 5 l m false s.val e.val j.val ≤ upG m.card s.val e.val j.val


def checkFront (d : Fin 4) (m : Mask) (c : ℕ) : Prop :=
  ∀ a : Fin 6,
    let y := BatchMenu.front a.val 5 d c m false
    y a.val 1 < BatchMenu.radix a.val ∧
      ∀ h : Fin 6, h.val ≤ a.val → pull y a.val 0 h.val ≤ upF m.card a.val h.val

def checkRear (l : ℕ) (m : Mask) : Prop :=
  ∀ e : Fin 6,
    let y := BatchMenu.back e.val 5 l m false
    y e.val 1 < BatchMenu.radix e.val ∧
      ∀ s : Fin 4, ∀ j : Fin 6, s.val ≤ e.val → j.val ≤ e.val →
        pull y e.val s.val j.val ≤ upG m.card s.val e.val j.val

theorem frontOK (d : Fin 4) (m : Mask) (ok : ∀ c : Fin 6,checkFront d m c.val) : Front d m := by
  intro c a h hh
  unfold frontRow
  rw [if_neg (by omega)]
  change initialRows 5 d c.val m false a.val 0 h.val ≤ upF m.card a.val h.val
  rw [frontRead 5 d c.val m false a.val h.val hh (ok c a).1]
  exact (ok c a).2 h hh

theorem rearOK (l : ℕ) (m : Mask) (ok : checkRear l m) : Rear l m := by
  intro s e j hs hj
  unfold backRow
  rw [if_neg (by omega)]
  rw [backRead 5 l m false e.val s.val j.val hs hj (ok e).1]
  exact (ok e).2 s j hs hj

#print axioms frontOK
#print axioms rearOK


def upperCell (p y s r f g : ℕ) :=
  if p < 2 then 0 else
  loop (fun a => loop (fun h =>
    let e := p-a+s+r
    let j := y-(h-r)
    if r ≤ h ∧ a ≤ p ∧ h-r ≤ y ∧ j ≤ e then
      (raiseTicket 5 a (upF f a h) * h.choose r) *
      (raiseTicket 5 e (upG g s e j) * (e-s).descFactorial r)
    else 0) (a+1)) 6

theorem upperCellBound {p y s r count lim : ℕ} {d : Fin 4} {m w : Mask}
    (budget : p+s ≤ 5) (hc : count ≤ 5) (fm : Front d m) (gm : 2 ≤ p → Rear (lateClass w lim) w) :
    sparseCell 5 p y s r .short (frontRow 5 d count m false)
      (backRow 5 (lateClass w lim) w false s) ≤ upperCell p y s r m.card w.card := by
  have front : ∀ a ≤ 5, ∀ h ≤ a,
      frontRow 5 d count m false a h ≤ upF m.card a h :=
    fun a ha h hh => fm ⟨count,by omega⟩ ⟨a,by omega⟩ ⟨h,by omega⟩ hh
  have early : ∀ a < 2, ∀ h ≤ a, frontRow 5 d count m false a h = 0 := by
    intro a ha h hh
    have u := front a (by omega) h hh
    have z : ∀ k : ℕ, upF k a h = 0 := by
      intro k
      interval_cases a <;> unfold upF FivePool.upF <;> split <;> first | rfl | omega
    exact Nat.eq_zero_of_le_zero (by rw [z] at u; exact u)
  simp only [sparseCell,upperCell,loopEq]
  split
  · refine le_of_eq ?_
    iterate 2
      apply sum_eq_zero
      intro t ht
      rw [mem_range] at ht
    rename_i a ha
    split
    · rw [early a (by omega) t (by omega)]
      simp [raiseTicket]
    rfl
  iterate 2
    apply sum_le_sum
    intro t ht
    rw [mem_range] at ht
  rename_i a ha
  split
  · have late : ∀ e ≤ 5, ∀ j ≤ e, s ≤ e →
        backRow 5 (lateClass w lim) w false s e j ≤ upG w.card s e j :=
      fun e he j hj es => gm (by omega) ⟨s,by omega⟩ ⟨e,by omega⟩ ⟨j,by omega⟩ es hj
    apply Nat.mul_le_mul
    · apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (front a (by omega) t (by omega)))
      unfold leftWeight
      split <;> simp
    apply Nat.mul_le_mul (Nat.mul_le_mul_right _ (late _ (by omega) _ (by omega) (by omega)))
    unfold rightWeight
    split <;> simp
  exact le_rfl

#print axioms upperCellBound

open PhysicalSum.ChainRim (broadCost sleepingNN)

def accum (f : ℕ → ℚ) : ℕ → ℚ
 | 0 => 0
 | n+1 => accum f n + f n

theorem accumEq (f : ℕ → ℚ) (n : ℕ) : accum f n = ∑ i ∈ range n,f i := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [accum,ih,sum_range_succ]

abbrev normT := PhysicalSum.ChainRim.PackedRow.MenuDP.factor

def bound (c v n j f g : ℕ) :=
  if 3 < c+n then 0 else
  accum (fun s => accum (fun r => accum (fun p => accum (fun y =>
    let x := upperCell p y s r f g
    if x=0 then 0 else (x:ℚ) / (normT 5 0 * normT 5 s) *
      broadCost s (c-v) (5-j) j (5-(c+n)) p y)
      6) (5-(c+n)+1)) 6) (c-v+1)

theorem broadPos (s R u j N p y : ℕ) : 0 ≤ broadCost s R u j N p y := by
  unfold broadCost
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (sleepingNN ..))

theorem roughBounded {c v n j : ℕ} {d : Fin 4} {m w : Mask}
    (hc : c+n ≤ 5) (hv : v ≤ c) (fm : Front d m)
    (gm : v+n ≤ 3 → Rear (lateClass w (v+n)) w) :
    rough sharedRaw.expand 5 d c v n j m w ≤ bound c v n j m.card w.card := by
  have eq : bound c v n j m.card w.card =
      ∑ s ∈ range (c-v+1), ∑ r ∈ range 6, ∑ p ∈ range (5-(c+n)+1), ∑ y ∈ range 6,
        (upperCell p y s r m.card w.card:ℚ) / (normT 5 0 * normT 5 s) *
        broadCost s (c-v) (5-j) j (5-(c+n)) p y := by
    simp only [bound,accumEq]
    split
    · symm
      iterate 4
        apply sum_eq_zero
        intro i hi
        rw [mem_range] at hi
      rename_i s hs r hr p hp
      simp [upperCell,show p < 2 by omega]
    iterate 4
      apply sum_congr rfl
      intro i hi
    split
    · rename_i e; rw [e]; simp
    rfl
  rw [eq]
  unfold rough
  simp only [if_pos (show v+n ≤ 5 by omega)]
  rw [sum_eq_single_of_mem Region.short (by simp)]
  · iterate 4
      apply sum_le_sum
      intro i hi
      rw [mem_range] at hi
    rename_i s hs r hr p hp
    have h : p+s ≤ 5 := by omega
    rw [sharedCell,sparseEq h (by omega),show Region.short.high = false by simp [Region.high]]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr
      (upperCellBound h (by omega) fm (fun hp => gm (by omega))))
      (mul_nonneg (factorOk ..).le (factorOk ..).le)) (broadPos ..)
  intro b _ hb
  simp only [smallCell sharedRaw (by decide : 5 ≤ 12) d c (v+n) m w b _ _ _ hb,abs_zero,zero_mul,sum_const_zero]

#print axioms roughBounded
abbrev D3 := finalLane HistU16B8N1.catalogue (2^500)
abbrev A3 (u : ℕ) := lanes shelf (2^500) u

def tail (c v f : ℕ) :=
  ∑ w : Mask, banded (5-c) (min (5-c) 2) fun n =>
    if 3 < c+n then 0 else ∑ j ∈ range (v+n+1),peak n (fun t => D3 w v n t j) *
      max 0 (bound c v n j f w.card)

theorem bandMono {n t : ℕ} (ht : t ≤ n) (F G : ℕ → ℚ)
    (h : ∀ i ≤ n,F i ≤ G i) : banded n t F ≤ banded n t G := by
  unfold banded lift scan
  apply sum_le_sum
  intro a ha
  apply mul_le_mul_of_nonneg_left _ (by unfold Cohorts.unit; positivity)
  apply sum_le_sum
  intro b hb
  apply mul_le_mul_of_nonneg_left _ (by unfold Cohorts.unit; positivity)
  apply h
  rw [mem_range] at ha hb
  omega

def MenuChecks : Prop :=
  (∀ d, ∀ m ∈ Bands.first d, Front d m) ∧ (∀ w,∀ i ≤ 3,Rear (lateClass w i) w)

theorem tailBound (ck : MenuChecks) {c v : ℕ} (hc : c ≤ 5) (hv : v ≤ c)
    (d : Fin 4) (m : Mask) (hm : m ∈ Bands.first d) :
    Tight.tailCost sharedRaw.expand 5 26 d D3 c v m ≤ tail c v m.card := by
  apply sum_le_sum
  intro w _
  apply bandMono (min_le_left ..)
  intro n hn
  have e (j) := roughBounded (j:=j) (show c+n ≤ 5 by omega) hv (ck.1 d m hm) (fun h => ck.2 w _ h)
  rw [if_pos (show n < 26 by omega)]
  split
  · rename_i t
    apply le_of_eq
    apply sum_eq_zero
    intro j _
    have z := e j
    rw [bound,if_pos t] at z
    rw [max_eq_left z,mul_zero]
  apply sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (e j)) (peakNN ..)

#print axioms tailBound



/- Round up to the next dyadic point. The panel and sweep lemmas
check the resulting numerals against the original rational expressions. -/
private def tickCount (x : ℚ) : ℕ :=
  (x.num.toNat * 2^360 + x.den - 1) / x.den

private def amount (a : Array ℕ) (i : ℕ) : ℚ := (a.getD i 0 : ℚ) / 2^360

private def specializeAt (i : ℕ) (f : ℕ → ℚ) :=
  match i with
  | 0 => f 0
  | n+1 => f (n+1)

private def panelCost (c v f : ℕ) :=
  ∑ w : Mask, banded (5-c) (min (5-c) 2) fun n =>
    if 3 < c+n then 0 else specializeAt n fun n => ∑ j ∈ range (v+n+1),
      peak n (fun t => D3 w v n t j) *
      max 0 (specializeAt j fun j => specializeAt w.card fun g => bound c v n j f g)

private def panelRow (i : ℕ) :=
  let c := i/16
  let v := i/4%4
  let f := i%4+1
  if v ≤ c ∧ c+f ≤ 4 then tickCount (panelCost c v f) else 0

set_option maxHeartbeats 400000000
private def panelTicks : Array ℕ := warmArray% 64 panelRow

def panel (c v f : ℕ) : ℚ :=
  if c ≤ 3 then amount panelTicks (16*c + 4*v + (f-1)) else 0

def startQ5 (d : Fin 4) (l : ℕ) :=
  ∑ m ∈ Bands.first d, banded (5-l) (min (5-l) 2) fun n =>
    ∑ v ∈ range (l+n+1),
      peak n (fun t => A3 16 7 m l n t v false + A3 16 7 m l n t v true) *
        max 0 (panel (l+n) v m.card)

private def seed (d : Fin 4) (l : ℕ) :=
  ∑ m ∈ Bands.first d, banded (5-l) (min (5-l) 2) fun n =>
    if 3 < l+n then 0 else ∑ v ∈ range (l+n+1),
      peak n (fun t => A3 16 7 m l n t v false + A3 16 7 m l n t v true) *
        max 0 (panel (l+n) v m.card)

private def firstCharge (l : ℕ) :=
  tickCount (max (max (seed 0 l) (seed 1 l)) (max (seed 2 l) (seed 3 l)))

/- Five distinct rate schedules suffice. The rate lemmas in FiveTightPrice
verify which schedule applies to each width and sweep. -/
private def rateAt (k l n j : ℕ) :=
  let i : Fin 3 := if k = 2 then 1 else if k = 3 then 2 else 0
  let p := if k = 0 then 0 else if k = 4 then 6 else 5
  majorant (A3 (Event.width i)) p l n j

private def rateWord (index : ℕ) : ℕ :=
  let k := index/6
  let l := index%6
  ∑ n ∈ range (6-l), ∑ j ∈ range (l+n+1),
    ((rateAt k l n j * 2^500).num.toNat <<< (512*(6*n+j)))

private def rateWords : Array ℕ := warmArray% 30 rateWord

def words (k l : ℕ) := rateWords.getD (6*k+l) 0

def tab (k l n j : ℕ) : ℚ :=
  (((words k l >>> (512*(6*n+j))) % (2^512) : ℕ):ℚ) / 2^500

private def sweep (k : ℕ) (row : Array ℕ) (l : ℕ) :=
  tickCount (fallback 5 26 l (tab k l) (amount row))

private def row0 : Array ℕ := warmArray% 6 firstCharge
private def row1 : Array ℕ := warmArray% 6 (sweep 0 row0)
private def row2 : Array ℕ := warmArray% 6 (sweep 0 row1)
private def row3 : Array ℕ := warmArray% 6 (sweep 0 row2)
private def row4 : Array ℕ := warmArray% 6 (sweep 0 row3)
private def row5 : Array ℕ := warmArray% 6 (sweep 0 row4)

private def row6 : Array ℕ := warmArray% 18 (fun x => sweep (x/6+1) row5 (x%6))
private def row7 : Array ℕ := warmArray% 18 (fun x =>
  tickCount (fallback 5 26 (x%6) (tab 4 (x%6)) (fun j => amount row6 (6*(x/6)+j))))

def ledgerQ5 (i p l : ℕ) : ℚ :=
  match p with
  | 0 => amount row0 l
  | 1 => amount row1 l
  | 2 => amount row2 l
  | 3 => amount row3 l
  | 4 => amount row4 l
  | 5 => amount row5 l
  | 6 => amount row6 (6*i+l)
  | 7 => amount row7 (6*i+l)
  | _ => 0

def cutoffQ5 (i : Fin 3) := ledgerQ5 i.val

def localStart (i : Fin 3) : Prop :=
  ∀ d : Fin 4, ∀ l : Fin 6, max 0 (startQ5 d l.val) ≤ cutoffQ5 i 0 l.val

def localSweep (i : Fin 3) : Prop :=
  ∀ p : Fin 7, ∀ l : Fin 6,
    max 0 (fallback 5 26 l.val (majorant (A3 (Event.width i)) p.val l.val) (cutoffQ5 i p.val)) ≤
    cutoffQ5 i (p.val+1) l.val

def finalInvoice :=
  (∑ i : Fin 3,Load.commonPrice i 4 *
    (∑ _ : Fin 4, Load.unitCap i * rootMix (Event.width i) 5
      (fun l => if l=0 then 0 else cutoffQ5 i 7 l))) * 10^6




def PanelChecks :=
  ∀ c ≤ 5, ∀ v ≤ c, ∀ f, 1 ≤ f → f ≤ 4 → tail c v f ≤ panel c v f

theorem startBound (menus : MenuChecks) (panels : PanelChecks)
    (u : ℕ) (d : Fin 4) (l : ℕ) (hl : l ≤ 5) :
    Tight.roughCost sharedRaw.expand 5 26 d (A3 u) D3 l ≤ startQ5 d l := by
  apply sum_le_sum
  intro m hm
  have size : 1 ≤ m.card ∧ m.card ≤ 4 := by
    have a : d ∈ m := (mem_filter.mp (mem_filter.mp hm).1).2
    exact ⟨Finset.card_pos.mpr ⟨d,a⟩,by simpa using card_le_univ m⟩
  apply bandMono (min_le_left ..)
  intro n hn
  rw [if_pos (show n<26 by omega)]
  apply sum_le_sum
  intro v hv
  rw [mem_range] at hv
  have same : ∀ t z, A3 u 7 m l n t v z = A3 16 7 m l n t v z := by
    intro t z
    simp [A3,lanes,shelf]
  simp_rw [same]
  have h := tailBound menus (c:=l+n) (v:=v) (by omega) (by omega) d m hm
  exact mul_le_mul_of_nonneg_left
    (max_le_max le_rfl (h.trans (panels (l+n) (by omega) v (by omega) _ size.1 size.2))) (peakNN ..)

theorem rollBound (menus : MenuChecks) (panels : PanelChecks)
    (i : Fin 3) (init : localStart i) (roll : localSweep i) (d : Fin 4)
    (p : ℕ) (hp : p ≤ 7) :
    ∀ l ≤ 5,loose 26 5 d (A3 (Event.width i)) D3 sharedRaw.expand p l ≤ cutoffQ5 i p l := by
  induction p with
  | zero =>
    intro l hl
    rw [loose]
    exact (max_le_max le_rfl (startBound menus panels _ d l hl)).trans (init d ⟨l,by omega⟩)
  | succ p ih =>
    intro l hl
    rw [loose]
    refine le_trans ?_ (roll ⟨p,by omega⟩ ⟨l,by omega⟩)
    refine max_le_max le_rfl ?_
    apply bandMono (min_le_left ..)
    intro n hn
    simp only [if_pos (show n<26 by omega)]
    apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    exact mul_le_mul_of_nonneg_left (ih (by omega) _ (by omega)) (peakNN ..)

def poolPolicy : Local := fun _ _ _ _ => false

theorem pooledInvoice (menus : MenuChecks) (panels : PanelChecks)
    (init : ∀ i,localStart i) (roll : ∀ i,localSweep i) :
    localCharge (2^500) 4 poolPolicy ≤ finalInvoice := by
  unfold localCharge charge finalInvoice
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (by unfold Load.commonPrice Load.common; positivity)
  unfold planRate
  rw [if_neg (by decide)]
  apply sum_le_sum
  intro d _
  apply mul_le_mul_of_nonneg_left _ (Load.capPos i)
  unfold rootMix
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro l hl
  rw [mem_range] at hl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [scheduled,canonical,RowPlan.initial,RowPlan.read,poolPolicy,Bool.false_eq_true,↓reduceIte]
  split
  · exact le_rfl
  exact rollBound menus panels i (init i) (roll i) d 7 le_rfl l (by change l < 6 at hl;omega)

#print axioms pooledInvoice

#print axioms accumEq
#print axioms broadPos
#print axioms bandMono
#print axioms startBound
#print axioms rollBound
