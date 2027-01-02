import Uniform2754ChainRadiusProofLateVacant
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
open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

variable {p : Paired.Pick (Fin n)} {incoming first : Bool}

theorem forcedCap {l : Mask} {u : ℕ} {f : Fin 4 → Bool}
    {a : Paired.Labeling l (Fin n)} (y : Paired.Choices g u 7 f (Paired.role a))
    (S : Finset (Fin n)) :
    (sharedSet (Paired.picked y) S).card + l.card*2 ≤ n := by
  have disj : Disjoint (sharedSet (Paired.picked y) S) (univ.image a) := by
    rw [disjoint_left]
    intro j hj ha
    obtain ⟨b,_,rfl⟩ := mem_image.mp ha
    have mem : Paired.picked y (a b) ∈ Paired.offers (g (a b)) u 7 f (Paired.role a (a b)) :=
      List.get_mem _ _
    rw [(mem_filter.mp hj).2,Paired.roleAt,Paired.offers] at mem
    split at mem
    · contradiction
    rw [Choice.reserved] at mem
    split at mem
    · simp at mem
    obtain ⟨x,_,hx⟩ := List.mem_map.mp mem
    split at hx
    · contradiction
    rename_i hne
    exact hne (Choice.plain.inj hx)
  have h := card_le_univ ((sharedSet (Paired.picked y) S) ∪ univ.image a)
  rw [card_union_of_disjoint disj,card_image_of_injective _ a.injective,card_univ,
    Fintype.card_prod,Fintype.card_coe,Fintype.card_bool,Fintype.card_fin] at h
  exact h

theorem forcedChecks (dom : Paired.History2754Arrival.domain 7 g) (h : 3 ≤ n) (k : n ≤ 5)
    (cap : ∀ m ∈ Paired.Duty.selected d incoming first,
      n ≤ (Partial.due incoming d m).card*2+1 ∨
      (n ≤ (Partial.due incoming d m).card*2+2 ∧ requestsAt m d ≠ [])) :
    RadiusChecks i d g p incoming first (fun _ _ _ => 0) := by
  intro m hm
  refine ⟨fun _ _ => le_rfl,?_⟩
  intro x l a y _ _
  have b (S : Finset (Fin n)) (t : Fin n → Status) :
      stats d g (Paired.picked y) t S .shared + l.card*2 ≤ n := by
    rw [shared_stat]
    exact forcedCap y _
  have muted : (mutedSet (Paired.picked y)).card ≤ 4 := by
    have t := muteCap y
    have e := forcedCap y univ
    omega
  let T1 := afterwards 7 g defer (Paired.picked y)
  have c := b (univ \ Cohorts.live T1) T1
  have z := cap m hm
  change n ≤ l.card*2+1 ∨ (n ≤ l.card*2+2 ∧ _) at z
  rcases z with e|⟨e,more⟩
  · exact (Sparse.totalEmpty (d:=d) (m:=m) (Event.width i) dom h (by omega) muted
      (Nat.le_of_add_le_add_right (le_trans c (by omega)))).le
  exact (spareTotal (Event.width i) dom h (by omega) muted more
    (Nat.le_of_add_le_add_right (le_trans c (by omega)))).le

theorem forcedThree {g3 : Fin 3 → Status} (p3 : Paired.Pick (Fin 3))
    (dom : Paired.History2754Arrival.domain 7 g3) (prior : incoming=true ∨ first=true) :
    RadiusChecks i d g3 p3 incoming first (fun _ _ _ => 0) := by
  apply forcedChecks dom (by decide) (by decide)
  intro m hm
  have duePos : (Partial.due incoming d m).Nonempty := by
    rcases prior with hi|hf
    · refine ⟨0,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
      simpa using hi
    exact (mem_filter.mp hm).2.resolve_left (by simp [hf])
  left
  have := card_pos.mpr duePos
  omega

#print axioms forcedThree

end LatePair
end Duty
end

open Bands.Cohorts.Early
variable {n : ℕ} {g : Fin n → Status} {i : Fin 3} {m : Mask} {d : Fin 4}
    {choose : Guide} {r : Fin n → Choice}

open PackedRow
namespace Duty
open Wide.History2754.Draws
local notation "T" => afterwards 7 g defer r

namespace LatePair

variable {p : Paired.Pick (Fin n)} {l : Mask} {u : ℕ} {f : Fin 4 → Bool}
    {a : Paired.Labeling l (Fin n)}
local notation "L" => (univ \ Cohorts.live T)

theorem sameStatus {j : Fin n} (h : j ∈ sharedSet r L) :
    T j = g j := by
  simp [afterwards,Status.after,(mem_filter.mp h).2,Choice.shape]

theorem eligibleCommon :
    Cohorts.eligible 8 (Early.shape T) =
      sharedSet r L ∩ Cohorts.eligible 8 (Early.shape g) := by
  ext j
  have eq (e : j ∈ sharedSet r L) :
      j ∈ Cohorts.eligible 8 (Early.shape T) ↔ j ∈ Cohorts.eligible 8 (Early.shape g) := by
    simp [Cohorts.eligible,layer,Cohorts.old,Cohorts.live,released,Early.shape,sameStatus e]
  constructor
  · intro h
    obtain ⟨off,dark⟩ := eligibleStatus h
    have e : j ∈ sharedSet r L :=
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,by simp [Cohorts.live,off]⟩,dark⟩
    exact mem_inter.mpr ⟨e,(eq e).mp h⟩
  intro h
  obtain ⟨e,h⟩ := mem_inter.mp h
  exact (eq e).mpr h

def pickFrequency (d : Fin 4) (g : Fin n → Status) (p : Paired.Pick (Fin n)) (k : Code) :=
  ((freeLabels g p ∩ Cohorts.eligible 8 (Early.shape g)).filter fun j => code d (g j) = k).card

theorem sameFrequency (h : freeLabels g p = sharedSet r L) :
    tenFrequency d g r = pickFrequency d g p := by
  funext c
  rw [pickFrequency,h,←eligibleCommon]
  rfl

theorem extraAge {j : Fin n} (h : j ∈ L \ sharedSet r L) :
    ageAt (T j) = 1 := by
  obtain ⟨mem,ne⟩ := mem_sdiff.mp h
  have nd : (r j).shape ≠ .dark := by
    intro e
    apply ne
    refine mem_filter.mpr ⟨mem,?_⟩
    cases x : r j with
    | plain q => rw [x] at e; exact congrArg Choice.plain e
    | muted k o b => rw [x] at e; contradiction
  have off := (mem_sdiff.mp mem).2
  have h1 : (T j).live ≠ true := fun h => off (mem_filter.mpr ⟨mem_univ _,h⟩)
  simp only [afterwards,Status.after,nd,if_false] at h1 ⊢
  split
  · rename_i on
    rw [if_pos on] at h1
    exact (h1 rfl).elim
  simp [ageAt,endUnits];omega
  
#print axioms sameFrequency
#print axioms extraAge
theorem freeAny {l : Mask} {u : ℕ} {f : Fin 4 → Bool} {a : Paired.Labeling l (Fin n)}
    (y : Paired.Choices g u 7 f (Paired.role a)) (ey : r=Paired.picked y)
    (hp : p = pickBand g r) :
    freeLabels g p = sharedSet r (univ \ Cohorts.live T) ∧ (Cohorts.live T).card = Paired.stays r := by
  have off (i : Fin n) (dark : (r i).shape = .dark) : (g i).live ≠ true := by
    have e : r i = .plain .dark := by
      cases x : r i with
      | plain q => rw [x] at dark; exact congrArg Choice.plain dark
      | muted k o b => rw [x] at dark; contradiction
    intro on
    subst r
    have mem : Paired.picked y i ∈ Paired.offers (g i) u 7 f (Paired.role a i) :=
      List.get_mem _ _
    rw [e] at mem
    cases z : Paired.role a i <;> simp [z,Paired.offers,Paired.menu,on,rootRuns] at mem
  constructor
  · ext i
    by_cases dark : (r i).shape = .dark
    · have idle := off i dark
      have e : r i = .plain .dark := by
        cases x : r i with
        | plain q => rw [x] at dark; exact congrArg Choice.plain dark
        | muted k o b => rw [x] at dark; contradiction
      simp only [hp,freeLabels,sharedSet,Cohorts.live,mem_filter,mem_sdiff,mem_univ]
      simp [afterwards,Status.after,pickBand,Paired.band,e,Choice.shape,idle]
    have e : r i ≠ .plain .dark := by intro he;rw [he] at dark;exact dark rfl
    cases on : (g i).live <;> simp [hp,freeLabels,sharedSet,pickBand,Paired.band,dark,e,on]
  unfold Cohorts.live Paired.stays
  apply congrArg Finset.card
  refine filter_congr fun i _ => ?_
  by_cases dark : (r i).shape=.dark
  · simp [afterwards,Status.after,dark,off i dark]
  cases z : ((r i).shape.atSlot 3).live <;>
    simp [afterwards,Status.after,dark,z,Status.live]

local notation "D" => (sharedSet r L)

theorem ageSum :
    stats d g r T L .age = (n-(Cohorts.live T).card-(D).card) + ∑ j ∈ D,ageAt (g j) := by
  have sub : D ⊆ L := filter_subset _ _
  rw [statsAt,←sum_sdiff sub]
  congr 1
  · have e : (∑ i ∈ L \ D, raw d g r T i .age) = (L \ D).card := by
      rw [card_eq_sum_ones]
      exact sum_congr rfl fun i h => extraAge h
    rw [e,card_sdiff_of_subset sub,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  exact sum_congr rfl fun i h => by simp only [raw,sameStatus h]

theorem kindSum (k : ℚ × ℕ) :
    stats d g r T L (.kind k) =
      (univ.filter fun i : ↥D => ((unitsAt d (g i.val):ℚ)/2048,ageAt (g i.val))=k).card := by
  rw [kind_stat]
  apply congrArg Finset.card
  exact filter_congr fun i _ => by rw [sameStatus i.property]

theorem plainDark {j : Fin n} (y : Paired.Choices g u 7 f (Paired.role a))
    (ey : r=Paired.picked y) : j ∈ D ↔ r j=.plain .dark := by
  refine ⟨fun h => (mem_filter.mp h).2,fun e => mem_filter.mpr ⟨?_,e⟩⟩
  have idle : (g j).live ≠ true := by
    intro on
    subst r
    have mem : Paired.picked y j ∈ Paired.offers (g j) u 7 f (Paired.role a j) :=
      List.get_mem _ _
    rw [e] at mem
    cases z : Paired.role a j <;> simp [z,Paired.offers,Paired.menu,on,rootRuns] at mem
  simp only [mem_sdiff,Cohorts.live,mem_filter,mem_univ]
  simp [afterwards,Status.after,e,Choice.shape,idle]

theorem withheldSum (y : Paired.Choices g u 7 f (Paired.role a))
    (ey : r=Paired.picked y) (d : Fin 4) :
    (∑ j,withheld d (r j)) =
      (n-(D).card)*(2^(d.val+1)-2) + (mutedSet r).card*2^(d.val+1) := by
  have one (j : Fin n) : withheld d (r j) =
      (if j ∉ D then 2^(d.val+1)-2 else 0) +
      (if j ∈ mutedSet r then 2^(d.val+1) else 0) := by
    simp only [plainDark y ey,mutedSet,mem_filter,mem_univ,true_and]
    cases r j with
    | plain x => cases x <;> simp [Choice.run,withheld]
    | muted k o b =>
      simp [Choice.run,withheld]
      fin_cases d <;> decide
  simp only [one,sum_add_distrib,←sum_filter,sum_const,smul_eq_mul]
  have eq : (univ.filter fun j => j ∉ D) = univ \ D := by ext; simp
  rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
  simp

#print axioms ageSum
#print axioms withheldSum
def compressed (n : ℕ) (d : Fin 4) (s μ b A : ℕ) (K : ℚ × ℕ → ℕ)
    (x : Data8) (j : ℕ) : Cell :=
  let z := n-s-x .count
  let sh := b-x .shared
  let age := n-j-z+(n-s-b+A-x .age)
  let on := n-z
  let cs := keys.map fun k => Assignment.Block.mk (K k - x (.kind k)) k.1 k.2
  let ctx : Context := ⟨n,sh,z-sh,n-j,age,j,4,cs⟩
  ⟨ctx,if on ≤ 5 then on else min n (blockLimit on),
    (n-b)*(2^(d.val+1)-2) + μ*2^(d.val+1), fun i =>
    Wide.demand n (Ordinary2754.cap n) 28 i 8 - n*(2^(i.val+1)-2) - μ*2^(i.val+1)⟩

def profile (d : Fin 4) (g : Fin n → Status) (p : Paired.Pick (Fin n)) (s μ : ℕ) :=
  let F := freeLabels g p
  compressed n d s μ F.card (∑ j ∈ F, ageAt (g j))
    (fun k => (univ.filter fun j : ↥F => ((unitsAt d (g j.val):ℚ)/2048,ageAt (g j.val))=k).card)

theorem profileEq (y : Paired.Choices g u 7 f (Paired.role a)) (ey : r=Paired.picked y)
    (hp : p = pickBand g r) (d : Fin 4) (x : Data8) (j : ℕ) :
    dataCell d r (stats d g r T L - x) j =
      profile d g p (Paired.stays r) (mutedSet r).card x j := by
  obtain ⟨common,live⟩ := freeAny y ey hp
  unfold profile
  rw [common]
  unfold compressed dataCell
  simp only [Pi.sub_apply,count_eq,ageSum,shared_stat,kindSum,card_sdiff_of_subset
    (subset_univ _),card_univ,Fintype.card_fin,live,withheldSum y ey,laterDue]

def compRow (u : ℕ) (d : Fin 4) (m : Mask) (g : Fin n → Status)
    (p : Paired.Pick (Fin n)) (s μ : ℕ) (v : Mask) (x : Summary8) :=
  if x.1 .count < 26 then max 0 (evalPowers u 8 v 1 s (x.1 .count)
    (x.1 .young) (fun j => max 0 ((adjust (if μ=0 then 2 else 4)
      (profile d g p s μ x.2 j)).bill n d m v (program n d)))) else 0

theorem compRowEq (y : Paired.Choices g u 7 f (Paired.role a)) (ey : r=Paired.picked y)
    (hp : p = pickBand g r) :
    priceRow u d m g r = compRow u d m g p (Paired.stays r) (mutedSet r).card := by
  funext v x
  simp only [priceRow,radiusTab,compRow,profileEq y ey hp,(freeAny y ey hp).2,radiusAt]

#print axioms compRowEq

variable {incoming first : Bool}
def compTotal (u : ℕ) (d : Fin 4) (m : Mask) (g : Fin n → Status)
    (p : Paired.Pick (Fin n)) (s μ : ℕ) :=
  ∑ v : Mask, binSum (catalogue (pickFrequency d g p)) (compRow u d m g p s μ v)

theorem compTotalEq (dom : Paired.History2754Arrival.domain 7 g)
    (y : Paired.Choices g u 7 f (Paired.role a)) (ey : r=Paired.picked y)
    (hp : p = pickBand g r) :
    total8 T u (radiusPrice d m g r) = compTotal u d m g p (Paired.stays r) (mutedSet r).card := by
  rw [totalGrouped _ dom]
  change (∑ v : Mask, binSum (catalogue (tenFrequency d g r)) (priceRow u d m g r v)) = _
  rw [compRowEq y ey hp,sameFrequency (freeAny y ey hp).1];rfl

def supQuote (u : ℕ) (d : Fin 4) (g : Fin n → Status)
    (p : Paired.Pick (Fin n)) (incoming : Bool) : Stack :=
  fun m _ s =>
    let t := (Partial.due incoming d m).card*2
    let b := (freeLabels g p).card
    if s+b ≤ n ∧ b+t ≤ n then
      max 0 ((range (t+1)).sup' (by simp) (compTotal u d m g p s))
    else 0

theorem supReceipt (dom : Paired.History2754Arrival.domain 7 g) :
    RadiusChecks i d g p incoming first (supQuote (Event.width i) d g p incoming) := by
  intro m hm
  constructor
  · intro t s
    unfold supQuote
    dsimp only
    split
    · exact le_max_left ..
    exact le_rfl
  intro x l a y hp _ V
  unfold V
  have h := freeAny y rfl hp
  let r := Paired.picked y
  have small : Paired.stays r + (freeLabels g p).card ≤ n := by
    rw [←h.2,h.1]
    have sub : (sharedSet r (univ \ Cohorts.live (afterwards 7 g defer r))).card ≤ (univ \ Cohorts.live (afterwards 7 g defer r)).card :=
      card_le_card (filter_subset _ _)
    rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at sub
    have low : (Cohorts.live (afterwards 7 g defer r)).card ≤ n := by simpa using card_le_univ (Cohorts.live (afterwards 7 g defer r))
    exact (Nat.add_le_add_left sub _).trans (Nat.add_sub_of_le low).le
  have forced : (freeLabels g p).card + l.card*2 ≤ n := by
    rw [h.1];exact forcedCap y _
  rw [compTotalEq dom y rfl hp]
  unfold supQuote
  dsimp only
  rw [if_pos ⟨small,forced⟩]
  exact le_trans (le_sup' _ (mem_range.mpr (Nat.lt_succ_of_le (muteCap y)))) (le_max_right ..)

open Paired.Duty in
theorem supPanel {w : Window} (lim : n ≤ 28) (h : Tagged 7 g w)
    (hp : Paired.weight g (Event.width i) 7 p ≠ 0) :
    terminalPanel (Event.width i) 26 d (netComputed guide i n d) incoming first g p ≤
      billEnd (Event.width i) w.k (Paired.load p) d incoming first
        (supQuote (Event.width i) d g p incoming) :=
  radiusStackBound lim h hp (supReceipt h.fit.ready)

#print axioms supPanel

end LatePair
end Duty
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
