import Uniform2754HighSourceOrbitFirstRoleBatch
import Uniform2754OrdinaryHistoryProbePickCount
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
section
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut.Plan
variable {j B m : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n} {s : Finset Spot}
variable (d : Plan n k r j i y xs)

def actual (s : Finset Spot) (B : ℕ) (x : Ticket) (b : Bucket n)
    (c : Chart n k (j+1) (j+12) B) :=
    (∀ u,u≤B → c.row d.frame d.w.width u x b) ∧
    ∃ (l : B≤44) (sub : s⊆slotsHere d.w.width d.w.depth)
      (S : Finset (Fin n)) (v : Fin n → Role) (a : ↥s ↪ Fin n)
      (e : d.ready B x b S v a), c=d.make l sub e

def applied (s : Finset Spot) (B : ℕ) (x : Ticket) (b : Bucket n) :=
  B≤44 ∧ s⊆slotsHere d.w.width d.w.depth ∧ d.permit s x b

theorem printed (s : Finset Spot) (B : ℕ) (x : Ticket) (b : Bucket n)
    (u : d.applied s B x b) : ∃ c,d.actual s B x b c := by
  obtain ⟨S,v,a,e⟩ := d.extract u.1 u.2.2
  exact ⟨d.make u.1 u.2.1 e,fun _ stop => d.emitted u.1 u.2.1 e u.2.2 stop,
    u.1,u.2.1,S,v,a,e,rfl⟩

def book (s : Finset Spot) (B : ℕ) : Finset (Chart n k (j+1) (j+12) B) :=
  (BatchPlan.compact (d.applied s B) (d.actual s B) (d.printed s B)).choose

theorem bookActual (c : Chart n k (j+1) (j+12) B) (h : c∈d.book s B) :
    ∃ x b,d.applied s B x b ∧ d.actual s B x b c :=
  (BatchPlan.compact (d.applied s B) (d.actual s B) (d.printed s B)).choose_spec.2 c h

def gate (s : Finset Spot) (B m : ℕ) (p : ℚ) (z : Scale) :=
  ∑ c∈d.book s B,c.amount d.frame d.w.width m p z
def direct (s : Finset Spot) (p : ℚ) :=
  probability (fun x => d.Q x ∧ firstFrame k x j=firstFrame k r j) * p *
    charge d.frame k (j+12) d.w.width (history (markedHistory d.A xs k r j)) univ s

inductive Scheme (n j : ℕ) where
  | basic (p : ℚ) (h : Route n (j+1) 44 p)
  | suffix (B m : ℕ) (p : ℚ) (z : Scale) (h : Route n (j+1) m p)
    (start : j+1 ≤ m) (stop : m ≤ B) (cut : j+12 ≤ B) (last : B≤44)

def amount (s : Finset Spot) : Scheme n j → ℚ
  | .basic p _ => d.direct s p
  | .suffix B m p z _ _ _ _ _ => d.gate s B m p z

theorem policy (lo : 29 ≤ n) (hi : n ≤ 73) (sub : s⊆slotsHere d.w.width d.w.depth)
    (u : Scheme n j) :
    avg (fun x => probability (d.permit s x)) ≤ d.amount s u := by
  cases u with
  | basic p h =>
    have z := d.early
    exact forFrame (r:=r) (i:=i) (y:=y) (s:=s) (xs:=xs) (f:=d.frame) (g:=d.w.width)
      (A:=d.A) lo hi (by omega) d.visibleQ h (d.permit s)
      (fun _ _ q => ⟨q.1.1,q.1.2.1,q.1.2.2.1,q.1.2.2.2,q.2⟩)
  | suffix B m p z h start stop cut last =>
    apply Chart.total (f:=d.frame) (g:=d.w.width) z lo hi h start stop cut last (d.book s B)
    intro x b v
    obtain ⟨c,e,a⟩ := (BatchPlan.compact (d.applied s B) (d.actual s B) (d.printed s B)).choose_spec.1
      x b ⟨last,sub,v⟩
    exact ⟨c,e,a.1 _ stop⟩

theorem total (lo : 29 ≤ n) (hi : n ≤ 73) (u : Finset Spot → Scheme n j)
    {q : ℚ} (hq : 1≤q) :
    q^(need n (j+12) d.w.depth d.w.width)*avg (fun x => probability (d.beginAt x)) ≤
      ∑ s∈(slotsHere d.w.width d.w.depth).powerset,
        factor q d.w.width d.w.depth s * d.amount s (u s) := by
  refine (windowBill (xs:=xs) (y:=y) (r:=r) (k:=k) hq d.w d.beginAt
    (fun _ _ h => h.2.2)).trans ?_
  exact sum_le_sum fun s h => mul_le_mul_of_nonneg_left
    (d.policy lo hi (mem_powerset.mp h) (u s)) (factorNN hq _ _ _)
#print axioms total
end AnyCut.Plan
end Suffix
end

section
section
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {B : ℕ}
theorem regroup (t B h : ℕ) (S : Finset (Fin n)) (c : S.card=h)
    (V : ℕ → Fin n → ℚ) :
    plain t B S V = 1 + ∑ r∈Icc 2 h,subsetCost S (V r) r / discount B t ^ (r-1) := by
  have f : ∀ U∈pairs S,U.card∈Icc 2 h := by
    intro U m
    obtain ⟨s,l⟩ := mem_filter.mp m
    exact mem_Icc.mpr ⟨l,c ▸ card_le_card (mem_powerset.mp s)⟩
  rw [plain,←sum_fiberwise_of_maps_to f]
  congr 1
  refine sum_congr rfl fun r u => ?_
  have m := (mem_Icc.mp u).1
  have eq : (pairs S).filter (fun x => x.card=r) = S.powersetCard r := by
    ext x
    rw [pairs,mem_filter,mem_filter,mem_powerset,mem_powersetCard]
    grind
  rw [eq,subsetCost,sum_div]
  exact sum_congr rfl fun T b => by rw [(mem_powersetCard.mp b).2]

theorem marginal (r h : ℕ) (v : Fin n → ℚ) (hi : r≤h) :
    (∑ S∈(univ : Finset (Fin n)).powersetCard h,subsetCost S v r) =
    ((n-r).choose (h-r):ℚ) * subsetCost univ v r := by
  let all := (univ : Finset (Fin n)).powersetCard
  have eq (S : Finset (Fin n)) : subsetCost S v r =
      ∑ T∈all r, if T⊆S then ∏ i∈T,v i else 0 := by
    rw [←sum_filter]
    have e : (all r).filter (fun T => T⊆S) = S.powersetCard r := by ext T; simp [all,and_comm]
    rw [e];rfl
  simp_rw [eq]
  rw [sum_comm]
  conv_rhs => rw [←eq univ,subsetCost,mul_sum]
  apply sum_congr rfl
  intro T m
  have c := (mem_powersetCard.mp m).2
  rw [←sum_filter,sum_const,nsmul_eq_mul,card_filter_powersetCard_subset T univ h
    (subset_univ _) (by omega),card_univ,Fintype.card_fin,c]

def count (n h r : ℕ) := h.choose r * r.factorial * (n-r).descFactorial (h-r)

theorem countEq (n h r : ℕ) (l : r≤h) :
    count n h r = h.factorial * (n-r).choose (h-r) := by
  rw [count,Nat.descFactorial_eq_factorial_mul_choose,←mul_assoc,
    Nat.choose_mul_factorial_mul_factorial l]

def countPrice (t B h : ℕ) (V : ℕ → Fin n → ℚ) :=
  (n.descFactorial h:ℚ) +
    ∑ r∈Icc 2 h,(count n h r:ℚ) * subsetCost univ (V r) r / discount B t ^ (r-1)

theorem injectPrice (t B h : ℕ) (V : ℕ → Fin n → ℚ) :
    (∑ z : Fin h ↪ Fin n,plain t B (univ.image z) V) = countPrice t B h V := by
  rw [Seam.Assignment.unordered h (fun S => plain t B S V)]
  have a := fun S (q : S∈(univ : Finset (Fin n)).powersetCard h) =>
    regroup t B h S (mem_powersetCard.mp q).2 V
  rw [sum_congr rfl a,sum_add_distrib,mul_add,sum_const,nsmul_eq_mul,mul_one,
    card_powersetCard,card_univ,Fintype.card_fin,sum_comm,mul_sum,countPrice,
    Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  congr 1
  refine sum_congr rfl fun r m => ?_
  have l := (mem_Icc.mp m).2
  rw [←sum_div,marginal r h _ l,countEq n h r l,Nat.cast_mul]
  ring
#print axioms injectPrice
end AnyCut
end Suffix
end

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {S : Finset Spot}

theorem mapped {X Y : Type} [DecidableEq X] [DecidableEq Y] (f : X ↪ Y)
    (r : ℕ) (s : Finset X) (V : Y → ℚ) :
    subsetCost (s.map f) V r = subsetCost s (fun x => V (f x)) r := by
  rw [subsetCost,powersetCard_map,sum_map,subsetCost]
  refine sum_congr rfl fun u _ => ?_
  change (∏ x∈u.map f,V x)=_
  rw [prod_map]

theorem scheduled (a : ↥S ↪ Fin n) (V : ℕ → ℚ) (zero : V 0=0) (r : ℕ) :
    subsetCost univ (fun i => V (stamp (schedule a) i)) r =
      subsetCost S (fun z => V z.1) r := by
  let L := univ.map a
  have no (i : Fin n) (h : i∉L) : schedule a i=none := by
    unfold schedule
    exact dif_neg fun ⟨z,e⟩ => h (mem_map.mpr ⟨z,mem_univ _,e⟩)
  have eq : subsetCost L (fun i => V (stamp (schedule a) i)) r =
      subsetCost univ (fun i => V (stamp (schedule a) i)) r := by
    apply sum_subset (powersetCard_mono (subset_univ L))
    intro T e m
    obtain ⟨i,u,h⟩ := not_subset.mp (show ¬ T ⊆ L from
      fun l => m (mem_powersetCard.mpr ⟨l,(mem_powersetCard.mp e).2⟩))
    apply prod_eq_zero u
    simp [stamp,no i h,zero]
  let val : ↥S ↪ Spot := ⟨Subtype.val,Subtype.val_injective⟩
  have image : univ.map val = S := by ext i;simp [val]
  have exactStamp (z : ↥S) : stamp (schedule a) (a z) = z.val.1 := by
    have m := (scheduleIff a (a z) z.val).mpr ⟨z,rfl,rfl⟩
    simp [stamp,m]
  have q := mapped val r univ (fun z => V z.1)
  rw [image] at q
  rw [←eq,mapped a,q]
  simp_rw [exactStamp]
  rfl

def priceLabels (n t B h : ℕ) (z : Scale) (S : Finset Spot) :=
  (n.descFactorial h:ℚ) +
    ∑ r∈Icc 2 h,(count n h r:ℚ) * subsetCost S (fun x => z.V r x.1) r / discount B t ^ (r-1)

theorem markerPrice (a : ↥S ↪ Fin n) (z : Scale) (zero : ∀ r, z.V r 0=0) (t B h : ℕ) :
    (∑ f : Fin h ↪ Fin n,plain t B (univ.image f)
      (fun r i => z.V r (stamp (schedule a) i))) = priceLabels n t B h z S := by
  rw [injectPrice,countPrice,priceLabels]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  rw [scheduled a (z.V r) (zero r) r]
#print axioms markerPrice
end AnyCut
end Suffix
end

section
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {a B m : ℕ} {s : Finset Spot}
namespace Chart
variable (W : Finset (Chart n k a t B))

def bare (c : Chart n k a t B) (f : FrameOf) (g : ℤ) :=
   (probability c.H / 2^c.bs.length) *
    (probability (history (held k f t g c.A c.D)) /
      ∏ i∈c.S,(2:ℚ)^(c.v i).bits.length)

theorem plainNN (z : Scale) (D : Fin n → Option Spot) (t B : ℕ) (S : Finset (Fin n)) :
    0 ≤ plain t B S (fun r i => z.V r (stamp D i)) := by
  unfold plain
  exact add_nonneg zero_le_one (sum_nonneg fun U _ =>
    div_nonneg (prod_nonneg fun _ _ => z.nn _ _) (by unfold discount;positivity))

theorem amountNN (c : Chart n k a t B) (m : ℕ) {p : ℚ} (h : 0 ≤ p) (z : Scale) :
    0 ≤ c.amount f g m p z := by
  unfold amount price
  exact mul_nonneg (mul_nonneg (div_nonneg (probNN _) (by positivity)) (by positivity))
    (mul_nonneg (mul_nonneg (probNN _) (by unfold base;positivity)) (plainNN z _ _ _ _))

def same (d : ↥s ↪ Fin n) (U : Finset (Fin n)) :=
  W.filter (fun c => c.D=schedule d ∧ c.S=U)

def pinned (d : ↥s ↪ Fin n) := W.filter (fun c => c.D=schedule d)

theorem split (z : Scale) (m : ℕ) {p : ℚ} (h : 0 ≤ p)
    (pick : ∀ c∈W,∃ d : ↥s ↪ Fin n,c.D=schedule d) :
    (∑ c∈W,c.amount f g m p z) ≤
      ∑ d : ↥s ↪ Fin n,∑ c∈pinned W d,c.amount f g m p z := by
  simp_rw [pinned,sum_filter]
  rw [sum_comm]
  refine sum_le_sum fun c e => ?_
  obtain ⟨d,u⟩ := pick c e
  refine le_trans ?_ (single_le_sum (f:=fun o : ↥s ↪ Fin n =>
    if c.D=schedule o then c.amount f g m p z else 0) ?_ (mem_univ d))
  · rw [if_pos u]
  intro i _
  split
  · exact amountNN _ _ h _
  exact le_rfl

theorem degree (d : ↥s ↪ Fin n) (z : Scale) (m : ℕ) (p : ℚ) (f : FrameOf) (g : ℤ) :
    (∑ c∈pinned W d,c.amount f g m p z) =
    ∑ h∈range (n+1),∑ U∈(univ : Finset (Fin n)).powersetCard h,
      (∑ c∈same W d U,c.bare f g) *
      (price p B m * base t B ^ h * plain t B U (fun r i => z.V r (stamp (schedule d) i))) := by
  have map : ∀ c∈pinned W d,c.S ∈ (univ : Finset (Finset (Fin n))) := fun _ _ => mem_univ _
  rw [←sum_fiberwise_of_maps_to map,←powerset_univ,sum_powerset,card_univ,Fintype.card_fin]
  refine sum_congr rfl fun h _ => sum_congr rfl fun U u => ?_
  have eq : (pinned W d).filter (fun c => c.S=U) = same W d U := by
    ext c;simp [pinned,same,and_assoc]
  rw [eq,sum_mul]
  refine sum_congr rfl fun c e => ?_
  obtain ⟨v,l⟩ := (mem_filter.mp e).2
  unfold amount bare
  rw [v,l,(mem_powersetCard.mp u).2]
  ring
#print axioms degree
end Chart
end AnyCut
end Suffix
end

variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
namespace Suffix
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
variable {k : Fin 3} {r x : Ticket}

namespace AnyCut
variable {a B m : ℕ} {s : Finset Spot}

def totalCensus (n t B m : ℕ) (p : ℚ) (z : Scale) (s : Finset Spot) (C : ℕ → ℚ) :=
  ∑ h∈range (n+1),C h * (price p B m * base t B ^ h) * priceLabels n t B h z s

namespace Chart
variable (W : Finset (Chart n k a t B))

def enough (s : Finset Spot) (f : FrameOf) (g : ℤ)
    (M : (↥s ↪ Fin n) → ℚ) (C : ℕ → ℚ) :=
  ∀ d : ↥s ↪ Fin n, ∀ U : Finset (Fin n),
  (∑ c∈same W d U,c.bare f g) ≤ M d * C U.card * U.card.factorial

theorem census (z : Scale) (zero : ∀ r,z.V r 0=0)
    (m : ℕ) {p : ℚ} (h : 0 ≤ p)
    {M : (↥s ↪ Fin n) → ℚ} {C : ℕ → ℚ} (coeff : enough W s f g M C)
    (d : ↥s ↪ Fin n) :
    (∑ c∈pinned W d,c.amount f g m p z) ≤ M d * totalCensus n t B m p z s C := by
  rw [degree,totalCensus,mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [←markerPrice d z zero,Seam.Assignment.unordered j
    (fun U => plain t B U (fun r i => z.V r (stamp (schedule d) i)))]
  simp only [mul_sum]
  refine sum_le_sum fun U e => ?_
  have b := coeff d U
  rw [(mem_powersetCard.mp e).2] at b
  refine (mul_le_mul_of_nonneg_right b (mul_nonneg
    (mul_nonneg (show 0 ≤ price p B m by unfold price;positivity)
    (show 0 ≤ base t B ^ j by unfold base;positivity)) (plainNN z (schedule d) t B U))).trans ?_
  exact le_of_eq (by ring)

theorem complete (z : Scale) (zero : ∀ r,z.V r 0=0)
    (m : ℕ) {p : ℚ} (h : 0 ≤ p)
    {M : (↥s ↪ Fin n) → ℚ} {C : ℕ → ℚ} (coeff : enough W s f g M C)
    (pick : ∀ c∈W,∃ d : ↥s ↪ Fin n,c.D=schedule d) :
    (∑ c∈W,c.amount f g m p z) ≤ (∑ d,M d) * totalCensus n t B m p z s C := by
  rw [sum_mul]
  exact (split W z m h pick).trans (sum_le_sum fun d _ => census W z zero m h coeff d)
end Chart

theorem Plan.priced {j : ℕ} {i : Fin 63} {y : ℤ} {xs : Demand n}
    (d : Plan n k r j i y xs) (z : Scale) (zero : ∀ r,z.V r 0=0)
    (m : ℕ) {p : ℚ} (h : 0 ≤ p)
    {M : (↥s ↪ Fin n) → ℚ} {C : ℕ → ℚ}
    (coeff : Chart.enough (d.book s B) s d.frame d.w.width M C) :
    d.gate s B m p z ≤ (∑ a,M a) * totalCensus n (j+12) B m p z s C := by
  refine Chart.complete _ z zero m h coeff ?_
  intro c v
  obtain ⟨x,b,_,_,l,u,S,w,a,e,rfl⟩ := d.bookActual _ v
  exact ⟨a,rfl⟩
#print axioms Plan.priced
end AnyCut
end Suffix
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
