import Uniform2754ChainRadiusProofTenCaps
import Uniform2754ChainRadiusProofDeck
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

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

variable {p : Paired.Pick (Fin n)} {u : ℕ} {w : Window}
open Paired.Duty

theorem decodeEq {freq : Code → ℕ} {E L : ℕ} (P : Possible n d w E L freq)
    (off : ∀ c, c ∉ ten → freq c = 0) :
    decode (n-w.k-E-L) w.x (tierSize freq 2) (tierSize freq 3) (flags freq) = freq := by
  have a := P.count
  have b := P.hot
  obtain ⟨c,e,h,j⟩ := sizes freq
  have bit (k : Code) (hk : k ∈ ten) (ht : 0 < tier k) (hl : tier k < 4)
      (hp : 2 < k.2.2.1) : (decide (0 < freq k)).toNat = freq k := by
    have low := (P.marks k hk ht hl hp).1
    by_cases z : freq k = 0
    · simp [z]
    have one : freq k = 1 := by omega
    simp [one]
  have f0 : (flags freq 0).toNat = freq (4,1,4,1) :=
    bit (4,1,4,1) (by decide) (by decide) (by decide) (by decide)
  have f1 : (flags freq 1).toNat = freq (8,0,8,1) :=
    bit (8,0,8,1) (by decide) (by decide) (by decide) (by decide)
  have f2 : (flags freq 2).toNat = freq (4,0,4,0) :=
    bit (4,0,4,0) (by decide) (by decide) (by decide) (by decide)
  have f3 : (flags freq 3).toNat = freq (8,0,8,0) :=
    bit (8,0,8,0) (by decide) (by decide) (by decide) (by decide)
  have f4 : (flags freq 4).toNat = freq (1,0,4,0) :=
    bit (1,0,4,0) (by decide) (by decide) (by decide) (by decide)
  have f5 : (flags freq 5).toNat = freq (1,0,8,0) :=
    bit (1,0,8,0) (by decide) (by decide) (by decide) (by decide)
  funext x
  by_cases m : x ∈ ten
  · simp only [ten,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [decode,f0,f1,f2,f3,f4,f5] <;> omega
  rw [off _ m]
  unfold decode
  split <;> first | rfl | (exfalso; apply m; decide)

theorem actualDecode (h : Tagged 7 g w) (hp : Paired.weight g u 7 p ≠ 0) (d : Fin 4) :
    let freq := pickFrequency d g p
    decode (n-w.k-Paired.load p false-Paired.load p true) w.x
      (tierSize freq 2) (tierSize freq 3) (flags freq) = freq := by
  apply decodeEq (possible h hp d)
  intro c hc
  unfold pickFrequency
  rw [eligibleFree h.fit.ready]
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨m,eq⟩ := mem_filter.mp hj
  apply hc
  rw [←eq]
  exact classified (h.fit.ready j) (by simpa using (mem_filter.mp m).2.2)

#print axioms actualDecode

theorem muteMin {l : Mask} {f : Fin 4 → Bool} {a : Paired.Labeling l (Fin n)}
    (y : Paired.Choices g u 7 f (Paired.role a)) :
    l.card ≤ (mutedSet (Paired.picked y)).card := by
  have sub : univ.image (fun j : ↥l => a (j,true)) ⊆ mutedSet (Paired.picked y) := by
    intro j hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hj
    have mem : Paired.picked y (a (k,true)) ∈
        Paired.offers (g (a (k,true))) u 7 f (Paired.role a (a (k,true))) := List.get_mem ..
    rw [Paired.roleAt,Paired.offers] at mem
    split at mem
    · contradiction
    simp [Choice.reserved] at mem
    rcases mem with e|e <;> simp [mutedSet,e]
  have bound := card_le_card sub
  have inj : Function.Injective (fun j : ↥l => a (j,true)) :=
    fun _ _ e => congrArg Prod.fst (a.injective e)
  rwa [card_image_of_injective _ inj,card_univ,Fintype.card_coe] at bound

theorem pickedCount (g : Fin n → Status) (r : Fin n → Choice) :
    Paired.load (pickBand g r) false + Paired.load (pickBand g r) true =
      Paired.History2754Arrival.count g r := by
  simp only [Paired.load,Paired.History2754Arrival.count,card_eq_sum_ones,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  cases e : (g j).live <;> by_cases x : (r j).shape = .dark <;>
    simp [pickBand,Paired.band,e,x] <;> split_ifs <;> simp_all <;> omega

def compactQuote (n u : ℕ) (d : Fin 4) (freq : Code → ℕ) (incoming : Bool) (c : ℕ) : Stack :=
  fun m _ s =>
    let f := (Partial.due incoming d m).card
    let b := mass freq (fun _ => 1)
    if s+b ≤ n ∧ f*2 ≤ c ∧ c < 26+f*2 then
      max 0 ((range (f+1)).sup' (by simp) (fun j => histTotal n u d m freq s (f+j)))
    else 0

variable {incoming first : Bool}
theorem compactReceipt (dom : Paired.History2754Arrival.domain 7 g) :
    RadiusChecks i d g p incoming first (compactQuote n (Event.width i) d
        (pickFrequency d g p) incoming (Paired.load p false+Paired.load p true)) := by
  intro m hm
  constructor
  · intro t s
    unfold compactQuote
    dsimp only
    split
    · exact le_max_left ..
    exact le_rfl
  intro x l a y hp low V
  unfold V
  have h := freeAny y rfl hp
  let r0 := Paired.picked y
  let t := afterwards 7 g defer r0
  have small : Paired.stays r0 + (freeLabels g p).card ≤ n := by
    rw [←h.2,h.1]
    have sub : (sharedSet r0 (univ \ Cohorts.live t)).card ≤ (univ \ Cohorts.live t).card :=
      card_le_card (filter_subset _ _)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at sub
    have low : (Cohorts.live t).card ≤ n := by simpa using card_le_univ (Cohorts.live t)
    exact (Nat.add_le_add_left sub _).trans (Nat.add_sub_of_le low).le
  have eq : Paired.load p false + Paired.load p true = Paired.History2754Arrival.count g r0 :=
    by rw [hp];exact pickedCount ..
  rw [compTotalEq dom y rfl hp,←histTotalEq dom]
  unfold compactQuote
  dsimp only
  rw [sizeEq dom,eq,if_pos ⟨small,obligated y,low⟩]
  apply le_trans _ (le_max_right ..)
  have mi := muteMin y
  have ma := muteCap y
  let j := (mutedSet (Paired.picked y)).card - l.card
  have mem : j ∈ range (l.card+1) := mem_range.mpr (by unfold j;omega)
  have e : l.card+j = (mutedSet (Paired.picked y)).card := Nat.add_sub_of_le mi
  conv_lhs => rw [←e]
  exact le_sup' (fun k => histTotal _ _ _ _ _ _ (l.card+k)) mem

theorem compactPanel [Fact _root_.Uniform2754.WarmReplay] {incoming first : Bool} (lim : n ≤ 28) (h : Tagged 7 g w)
    (hp : Paired.weight g (Event.width i) 7 p ≠ 0) :
    terminalPanel (Event.width i) 26 d (netComputed guide i n d) incoming first g p ≤
      billEnd (Event.width i) w.k (Paired.load p) d incoming first
        (compactQuote n (Event.width i) d (pickFrequency d g p) incoming
          (Paired.load p false+Paired.load p true)) :=
  radiusStackBound lim h hp (compactReceipt h.fit.ready)

#print axioms compactPanel

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000

open PhysicalSum.ChainRim.Duty
open PhysicalSum.ChainRim.Duty.LatePair

abbrev Address := ℕ × ℕ × Flags

def atAddress (n : ℕ) (w : Window) (E L : ℕ) (a : Address) :=
  LatePair.decode (n-w.k-E-L) w.x a.1 a.2.1 a.2.2

def addresses (n : ℕ) (d : Fin 4) (w : Window) (E L : ℕ) : Finset Address :=
  ((range (w.y+1)) ×ˢ (range ((if d.val ≤ 1 then w.z else 0)+1)) ×ˢ
      (univ : Finset Flags)).filter (fun a => LatePair.Possible n d w E L (atAddress n w E L a))

def invoice (i : Fin 3) (n : ℕ) (d : Fin 4) (incoming first : Bool)
    (w : Window) (E L : ℕ) (a : Address) :=
  Paired.Duty.billEnd (Event.width i) w.k (fun t => if t then L else E) d incoming first
    (compactQuote n (Event.width i) d (atAddress n w E L a) incoming (E+L))

def tenMenus : Menus :=
  fun i n d incoming first w E L =>
    (insert 0 ((addresses n d w E L).image (invoice i n d incoming first w E L))).max'
      (insert_nonempty _ _)

theorem tenSupport [Fact _root_.Uniform2754.WarmReplay] {i : Fin 3} {n : ℕ} {d : Fin 4} {w : Window}
    {g : Fin n → Status} {incoming first : Bool} (hi : n ≤ 28) (h : Paired.Duty.Tagged 7 g w) :
    Paired.Duty.Supports (Event.width i) 26 d (netComputed PhysicalSum.ChainRim.guide i n d)
      incoming first g w (tenMenus i n d) := by
  intro p hp
  apply (compactPanel hi h hp).trans
  let E := Paired.load p false
  let L := Paired.load p true
  let freq := pickFrequency d g p
  have H : LatePair.Possible n d w E L freq := LatePair.possible h hp d
  let a : Address := (tierSize freq 2,tierSize freq 3,flags freq)
  have val : atAddress n w E L a = freq := actualDecode h hp d
  have mem : a ∈ addresses n d w E L := by
    refine mem_filter.mpr ⟨?_,by rw [val];exact H⟩
    exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le H.warm),mem_product.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le H.cold),mem_univ _⟩⟩
  have eq : Paired.load p = (fun t => if t then L else E) := by funext t; cases t <;> rfl
  change _ ≤ tenMenus i n d incoming first w E L
  change Paired.Duty.billEnd _ _ _ _ _ _ (compactQuote n _ d freq incoming (E+L)) ≤ _
  rw [eq,←val]
  exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem (invoice i n d incoming first w E L) mem))

theorem tenDue [Fact _root_.Uniform2754.WarmReplay] : Due PhysicalSum.ChainRim.guide (deck (continuation tenMenus) (onLast tenMenus)) := by
  apply dutyMenus
  intro i n lo hi d
  constructor
  · intro incoming g w h
    exact tenSupport hi h
  intro g h
  exact tenSupport hi (Paired.Duty.Tagged.start ⟨Paired.Duty.fits h,h.ready,h.marks⟩)

#print axioms tenDue

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Radius
