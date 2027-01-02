import Uniform2754SmallDueExact
import Uniform2754ChainRadiusProofPalette
import Uniform2754SmallDueCanonical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open Pool Pool.BatchData Assignment Bands Bands.Cohorts
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
section
section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
variable {z : Fin n → Run}
local notation "T" => afterwards 7 g defer r


def radiusAt (r : Fin n → Choice) : ℕ :=
  if (mutedSet r).card = 0 then 2 else 4

open Wide.History2754.Witness.Repeated
variable {u : ℕ} {j : Fin n} {b : Fin n → Run}

theorem radiusSlot (hu : Width u)
    (dom : Paired.History2754Arrival.domain 8 (afterwards 7 g defer r))
    (hb : b ∈ Wide.available u 8 (afterwards 7 g defer r))
    (h : j ∈ Assignment.extra r b) (t : Wide.Ticket) :
    t.rate u 8 (status g r b j) ≤ (slotUnits (radiusAt r) t : ℚ) / 2048 := by
  obtain ⟨late,notCommon⟩ := mem_sdiff.mp h
  have dark : b j = .dark := (mem_filter.mp late).2
  have hit : (r j).shape ≠ .dark := by
    intro e
    have quiet : r j = .plain .dark := by
      cases f : r j with
      | plain p => rw [f] at e; exact congrArg Choice.plain e
      | muted a l t => rw [f] at e; contradiction
    exact notCommon (mem_filter.mpr ⟨mem_univ _,quiet,dark⟩)
  have inactive : (afterwards 7 g defer r j).live ≠ true :=
    fun z => Cohorts.activeLive hb (mem_filter.mpr ⟨mem_univ _,z⟩) dark
  have old := dom j
  have stat : status g r b j = afterwards 7 g defer r j := by
    simp only [status,Wide.plainAfter,dark,Status.after,Choice.shape,if_true]
  rw [stat]
  unfold afterwards Status.after at old inactive ⊢
  rw [if_neg hit] at old inactive ⊢
  by_cases e : ((r j).shape.atSlot 3).live = true
  · rw [if_pos e] at inactive
    exact (inactive rfl).elim
  rw [if_neg e] at old ⊢

  unfold radiusAt
  split
  next e =>
    have eq : r j = .plain ((r j).run) := by
      by_contra bad
      have hmem : j ∈ mutedSet r := mem_filter.mpr ⟨mem_univ _, bad⟩
      rw [card_eq_zero.mp e] at hmem
      contradiction
    refine slotBound hu old.2.1 ?_ ?_ t <;>
      rw [eq] <;> simp only [Choice.radius] <;> split <;> decide
  next =>
    refine lateDuty hu old.2.1 ?_ t
    rcases old.2.2.1 with h|h|h <;> omega

def adjust (w : ℕ) (c : Cell) : Cell := { c with ctx := { c.ctx with radius := w } }

def radiusPrice (d : Fin 4) (m : Mask) (g : Fin n → Status) (r : Fin n → Choice) : Price8 n :=
  fun v S j => max 0 ((adjust (radiusAt r) (indexedCell d g r (lateSet (afterwards 7 g defer r) S) j)).bill
    n d m v (program n d))

theorem radiusReceipt (lim : n ≤ 28)
    (old : Paired.History2754Arrival.domain 7 g)
    (dom : Paired.History2754Arrival.domain 8 (afterwards 7 g defer r)) :
    dutyReceipt guide i d m g r (radiusPrice d m g r) := by
  intro z hz _ _
  have hu : Width (Event.width i) := by fin_cases i <;> unfold Width <;> decide
  let h := clearLast (g:=g) (r:=r) hz
  refine tariffsFromRun (exactPrices h d) hu old (by simpa using lim) (w:=radiusAt r)
    (fun _ hj => radiusSlot hu dom hz hj) ?_
  intro v
  have eq := congrArg (adjust (radiusAt r)) (index_eq h d)
  apply le_trans _ (le_max_right _ _)
  unfold radiusPrice
  apply le_trans _ (le_max_right _ _)
  rw [←support_eq hz,←eq]
  exact le_rfl

#print axioms radiusSlot
#print axioms radiusReceipt
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open Duty

variable {p : Paired.Pick (Fin n)} {incoming first : Bool} {w : Window}

def RadiusChecks (i : Fin 3) (d : Fin 4) (g : Fin n → Status)
    (p : Paired.Pick (Fin n)) (incoming first : Bool) (F : Stack) :=
  ∀ m ∈ Duty.selected d incoming first,
    (∀ a s, 0 ≤ F m a s) ∧
    ∀ x : Bits 4, let l := Partial.due incoming d m
    ∀ a : Paired.Labeling l (Fin n), ∀ y : Paired.Choices g (Event.width i) 7 (stencil 7 x) (Paired.role a),
      p = pickBand g (Paired.picked y) →
      Paired.History2754Arrival.count g (Paired.picked y) < 26+l.card*2 →
      let V := Duty.radiusPrice d m g (Paired.picked y);
        total8 (afterwards 7 g defer (Paired.picked y)) (Event.width i) V ≤
          F m (Paired.tagOf l (Paired.picked y)) (Paired.stays (Paired.picked y))

theorem radiusStackBound (lim : n ≤ 28) (h : Tagged 7 g w)
    (hp : Paired.weight g (Event.width i) 7 p ≠ 0) {F : Stack}
    (cert : RadiusChecks i d g p incoming first F) :
    terminalPanel (Event.width i) 26 d (netComputed guide i n d) incoming first g p ≤
      billEnd (Event.width i) w.k (Paired.load p) d incoming first F := by

  apply dutyStackBound lim h.fit.toFullFits h.fit.ready hp
  intro m hm
  refine ⟨(cert m hm).1, ?_⟩
  intro x l a y eq low
  exact ⟨Duty.radiusPrice d m g (Paired.picked y), fun _ _ _ => le_max_left _ _,
    Duty.radiusReceipt lim h.fit.ready (Paired.History2754Arrival.next h.fit.ready y),
    (cert m hm).2 x a y eq low⟩

#print axioms radiusStackBound
end

section
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

def radiusTab (u : ℕ) (d : Fin 4) (m : Mask) (r : Fin n → Choice)
    (k : ℕ) (base : Data8) (v : Mask) (p : Data8 × Data8) :=
  if p.1 .count < 26 then max 0 (evalPowers u 8 v 1 k (p.1 .count)
    (p.1 .young) (fun j => max 0 ((adjust (radiusAt r) (dataCell d r (base-p.2) j)).bill n d m v (program n d)))) else 0

theorem radiusTable (u : ℕ) (v : Mask) (S : Finset (Fin n)) :
    radiusTab u d m r (Cohorts.live T).card (stats d g r T (univ \ Cohorts.live T)) v
      (∑ i ∈ S,unitStats d g r T i) =
    (if S.card < 26 then max 0 (evalPowers u 8 v 1 (Cohorts.live T).card S.card
      (S ∩ layer 8 2 (Bands.Cohorts.Early.shape T)).card (radiusPrice d m g r v S)) else 0) := by
  rw [stat_pair]
  unfold radiusPrice
  simp only [radiusTab,count_eq,young_eq,remain,cell_eq]

theorem radiusSum (u : ℕ) (bs : List (Band (Data8 × Data8)))
    (h : Split (fee8 T u) (unitStats d g r T) (Cohorts.eligible 8 (Bands.Cohorts.Early.shape T)) bs) :
    total8 T u (radiusPrice d m g r) =
      ∑ v : Mask,binSum bs (radiusTab u d m r (Cohorts.live T).card
        (stats d g r T (univ \ Cohorts.live T)) v) := by
  refine sum_congr rfl fun v _ => ?_
  rw [←collapse h]
  unfold Bands.Cohorts.Early.groupPrice
  exact sum_congr rfl fun S _ => by rw [radiusTable];rfl


theorem total8Nonneg (u : ℕ) (V : Price8 n) : 0 ≤ total8 g u V := by
  apply sum_nonneg
  intro v _
  apply sum_nonneg
  intro S _
  apply mul_nonneg
  · exact prod_nonneg fun _ _ => mul_nonneg (by norm_num) (Status.ratePos ..)
  split
  · exact le_max_left _ _
  exact le_rfl

def grouped (u : ℕ) (d : Fin 4) (m : Mask) (g : Fin n → Status) (r : Fin n → Choice) :=
  ∑ v : Mask,binSum (catalogue (tenFrequency d g r)) (radiusTab u d m r
    (Cohorts.live (afterwards 7 g defer r)).card
    (stats d g r (afterwards 7 g defer r) (univ \ Cohorts.live (afterwards 7 g defer r))) v)

theorem totalGrouped (u : ℕ) (h : Paired.History2754Arrival.domain 7 g) :
    total8 T u (radiusPrice d m g r) = grouped u d m g r :=
  radiusSum (r:=r) (m:=m) u _ (canonical (r:=r) u d h)

theorem groupedNonneg (u : ℕ) (h : Paired.History2754Arrival.domain 7 g) :
    0 ≤ grouped u d m g r := by
  rw [←totalGrouped _ h]
  exact total8Nonneg _ _

/-- All hits with 26 or more activations are charged separately. -/
theorem omitted (u k : ℕ) (base : Data8) (v : Mask) (p : Data8 × Data8)
    (big : 26 ≤ p.1 .count) : radiusTab u d m r k base v p = 0 :=
  if_neg (not_lt.mpr big)

#print axioms totalGrouped
#print axioms groupedNonneg
#print axioms omitted
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

abbrev Summary8 := Data8 × Data8
def codesBill (freq : Code → ℕ) : List Code → (Summary8 → ℕ) → ℕ
  | [],F => F 0
  | c::cs,F => ∑ k ∈ range (freq c+1), (freq c).choose k * (c.1^k *
      codesBill freq cs (fun x => F (k • (feature c,feature c) + x)))

inductive Reached (freq : Code → ℕ) : List Code → Summary8 → Prop where
  | zero : Reached freq [] 0
  | add {cs : List Code} {c : Code} {x : Summary8} {k : ℕ}
      (ok : k ∈ range (freq c + 1)) (tail : Reached freq cs x) :
      Reached freq (c::cs) (k • (feature c,feature c) + x)

theorem forward (freq : Code → ℕ) (cs : List Code) (scale : ℕ)
    (F : Summary8 → ℚ) (M : Summary8 → ℕ)
    (bound : ∀ x, Reached freq cs x → F x * scale ≤ (M x : ℚ)) :
    binSum (cs.map fun c => (freq c,unpack c)) F * scale ≤ (codesBill freq cs M : ℚ) := by
  induction cs generalizing F M with
  | nil => exact bound 0 .zero
  | cons c cs ih =>
    rw [List.map_cons,binSum,codesBill,sum_mul,Nat.cast_sum]
    apply sum_le_sum
    intro k hk
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,mul_assoc,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply mul_le_mul_of_nonneg_left _ (by change 0 ≤ (c.1:ℚ)^k; positivity)
    exact ih _ _ fun x hx => bound _ (.add hk hx)

def forwardingTotal (freq : Code → ℕ) (M : Mask → Summary8 → ℕ) :=
  ∑ v : Mask, codesBill freq ten (M v)

def priceRow (u : ℕ) (d : Fin 4) (m : Mask) (g : Fin n → Status) (r : Fin n → Choice) :=
  radiusTab u d m r (Cohorts.live (afterwards 7 g defer r)).card
    (stats d g r (afterwards 7 g defer r) (univ \ Cohorts.live (afterwards 7 g defer r)))

theorem integerBound (u : ℕ) (h : Paired.History2754Arrival.domain 7 g)
    (scale : ℕ) (hp : 0 < scale) (M : Mask → Summary8 → ℕ)
    (pay : ∀ v (x : Summary8), Reached (tenFrequency d g r) ten x → x.1 .count < 26 → priceRow u d m g r v x * scale ≤ (M v x : ℚ)) :
    total8 T u (radiusPrice d m g r) ≤ (forwardingTotal (tenFrequency d g r) M : ℚ) / scale := by
  rw [totalGrouped _ h,le_div_iff₀ (by positivity : (0:ℚ)<scale)]
  unfold grouped forwardingTotal
  rw [sum_mul,Nat.cast_sum]
  apply sum_le_sum
  intro v _
  apply forward
  intro x hx
  by_cases small : x.1 .count < 26
  · exact pay v x hx small
  rw [omitted _ _ _ _ _ (not_lt.mp small),zero_mul]
  positivity

#print axioms integerBound
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
