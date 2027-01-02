import Uniform2754ChainLateProofDpBinomial
import Uniform2754ChainLateProofVirgin
import Uniform2754ChainLateProofStop
import Uniform2754ChainLateProofDpSchedule
import Uniform2754ChainLateProofDpBoxSum
import Uniform2754ChainLateProofDpCarry
import Uniform2754ChainLateProofDpBackward
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
variable {n : ℕ} (k : Fin 3) (x : Ticket)

def initialSet (y : Bucket n) := selectedSet (fun v => together k x v 0) y

theorem initial_average (f : ℕ → ℚ) (n : ℕ) :
    avg (fun y : Bucket n => f (initialSet k x y).card) =
      ∑ i ∈ range (n+1), (n.choose i : ℚ) *
        ((1 / (Event.width k : ℚ)) ^ i * (1 - 1 / (Event.width k : ℚ)) ^ (n-i) * f i) := by
  have on : probability (fun v => together k x v 0) = 1 / Event.width k := by
    unfold probability Masks.ind together
    simp_rw [firstSite k x]
    simpa only [segment,pow_zero,mul_one,range_one,sum_singleton] using
      startMean k (t:=0) (by decide) (Event.owner k x) (fun _ => 1)
  have off : probability (fun v => ¬together k x v 0) = 1 - 1 / Event.width k := by
    have ne : (Event.width k : ℚ) ≠ 0 := by exact_mod_cast (Event.limits k).1.ne'
    unfold together
    simp_rw [firstSite k x]
    change probability (offOwner k (Event.owner k x)) = _
    rw [offProb,sub_div,div_self ne]
  unfold initialSet
  rw [select_mean,on,off]

end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
variable {n j : ℕ} {k : Fin 3} {x : Ticket} {y : Bucket n} {a : Schedule n j}
    {r : Fin n → ℕ}
open CensusDp

def initialHistory (m : ℕ) : Hist := ⟨m,false,m,0,[],[],0⟩

theorem initial_state (plan : admissibleStops k x y a r) (coarse : Bool) :
    stateAt coarse k x y a 0 = initialHistory (initialSet k x y).card := by
  have small : ¬1 < (restart k x y a 0).card := by
    rw [pending_iff plan]
    simp
  have empty : pending a 0 = ∅ := by simp [pending,pendingAt]
  have eq : retained k x y a 0 = initialSet k x y := by
    simp [retained,reached,initialSet,selectedSet]
  obtain ⟨l,d⟩ := begin_masks (eligibility k x y a) 0 (retained k x y a 0)
  simp only [Nat.mul_zero] at l d
  simp only [stateAt,registers,Nat.zero_le,if_true,Nat.zero_div,l,d,atReset,empty,
    union_empty,small,decide_false,flagsAt,record,initialHistory]
  rw [eq]

end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

theorem sample_cover {K : Type} (hj : j < 44)
    (nodes : ℕ → K → Finset (Sample n j)) (cap : ℕ → K → ℚ)
    (carry : ℕ → K → Sample n j → ℚ) (one : ∀ t b d, 1 ≤ carry t b d)
    (endAt : ∀ b d, carry (j+1) b d = 1)
    (leaf : ∀ b, (∑ d ∈ nodes (j+1) b, atomMass d) ≤ cap (j+1) b)
    (step : ∀ t < j+1, ∀ b, ∃ B : Finset (K × ℚ),
      (∀ c ∈ B, 0 ≤ c.2) ∧
      (∀ d ∈ nodes t b, ∃ c ∈ B, d ∈ nodes (t+1) c.1 ∧
        sampleFee k t d * carry t b d ≤ c.2 * carry (t+1) c.1 d) ∧
      (∑ c ∈ B, c.2 * cap (t+1) c.1) ≤ cap t b)
    (roots : Finset K) (start : ∀ d ∈ samples k p n j, ∃ b ∈ roots, d ∈ nodes 0 b) :
    avg (fun x => avg (fun y : Bucket n => payments k p j x y)) ≤ ∑ b ∈ roots, cap 0 b := by
  rw [sample_sum k p hj]
  let pay := CensusDp.suffix (j+1) (sampleFee k) (atomMass (n:=n) (j:=j)) 0
  have pos (d : Sample n j) : 0 ≤ pay d :=
    mul_nonneg (prod_nonneg fun _ _ => sample_nn k _ d) (atom_nn d)
  refine (sum_cover _ roots (nodes 0) pay (fun _ => pay) (fun _ _ d _ => pos d) ?_).trans ?_
  · intro d hd
    obtain ⟨b,hb,m⟩ := start d hd
    exact ⟨b,hb,m,le_rfl⟩
  · exact sum_le_sum fun b _ => carry_cover _ _ _ nodes cap carry atom_nn
      (fun t _ d => sample_nn k t d) one endAt leaf step 0 (Nat.zero_le _) b

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

structure Cell (n j : ℕ) where
  target : Ticket → Prop
  lane : Fin n → Ticket → Prop
  trace : Trace n j
  mask : ℕ → Finset (Fin n)

def withinCell (t : ℕ) (b : Cell n j) (d : Sample n j) :=
  inside b.target b.lane d.1 d.2.1 ∧
    (∀ u : Fin (j+1), u.val < t → d.2.2.1 u = b.trace u) ∧
      ∀ u < t, d.2.2.2 u = b.mask u

theorem leaf_bound (U : Finset (Sample n j)) (b : Cell n j)
    (paid : ∀ d ∈ U, d ∈ samples k p n j)
    (sub : ∀ d ∈ U, withinCell (j+1) b d) :
    (∑ d ∈ U, atomMass d) ≤ boxMass b.target b.lane := by
  refine terminal_box U (terminal_inj k p U paid ?_ ?_) _ _ (fun d hd => (sub d hd).1)
  · intro d hd e he
    funext u
    exact ((sub d hd).2.1 u u.isLt).trans ((sub e he).2.1 u u.isLt).symm
  · intro d hd e he t ht
    exact ((sub d hd).2.2 t (Nat.lt_succ_of_le ht)).trans
      ((sub e he).2.2 t (Nat.lt_succ_of_le ht)).symm

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

abbrev Seed (n : ℕ) := Site × Finset (Fin n)

def seedOf (x : Ticket) (y : Bucket n) : Seed n :=
  ((Event.path k x).site 0,initialSet k x y)

def seedCell (j : ℕ) (s : Seed n) : Cell n j :=
  ⟨fun x => (Event.path k x).site 0 = s.1,
    fun i v => (Event.path k v).site 0 = s.1 ↔ i ∈ s.2,
    fun _ => (∅,∅),fun _ => ∅⟩

theorem seed_inside (s : Seed n) (x : Ticket) (y : Bucket n) :
    inside (seedCell k j s).target (seedCell k j s).lane x y ↔ seedOf k x y = s := by
  change ((Event.path k x).site 0 = s.1 ∧
    ∀ i, (Event.path k (y i)).site 0 = s.1 ↔ i ∈ s.2) ↔ _
  constructor
  · rintro ⟨hx,hy⟩
    apply Prod.ext hx
    ext i
    simpa [seedOf,initialSet,selectedSet,together,hx] using hy i
  · rintro rfl
    refine ⟨rfl,fun i => ?_⟩
    change together k x (y i) 0 ↔ i ∈ initialSet k x y
    exact ⟨fun h => Finset.mem_filter.mpr ⟨mem_univ _,h⟩,fun h => (Finset.mem_filter.mp h).2⟩

theorem seed_start (d : Sample n j) :
    withinCell 0 (seedCell k j (seedOf k d.1 d.2.1)) d :=
  ⟨(seed_inside k _ _ _).mpr rfl,fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ h => (Nat.not_lt_zero _ h).elim⟩

theorem seed_sum (j : ℕ) (B : Finset (Seed n)) (f : ℕ → ℚ) (nn : ∀ i, 0 ≤ f i) :
    (∑ s ∈ B, boxMass (seedCell k j s).target (seedCell k j s).lane * f s.2.card) ≤
      ∑ i ∈ range (n+1), (n.choose i : ℚ) *
        ((1 / (Event.width k : ℚ)) ^ i * (1 - 1 / (Event.width k : ℚ)) ^ (n-i) * f i) := by
  let F := fun (x : Ticket) (y : Bucket n) => f (initialSet k x y).card
  refine (disjoint_boxes B (fun s => (seedCell k j s).target)
    (fun s => (seedCell k j s).lane) (fun s => f s.2.card) F
    (fun _ _ => nn _) ?_ ?_).trans ?_
  · intro x y b _ hb c _ hc
    exact ((seed_inside k b x y).mp hb).symm.trans ((seed_inside k c x y).mp hc)
  · intro x y b _ hb
    rw [←(seed_inside k b x y).mp hb]
    exact le_rfl
  · unfold F
    simp_rw [initial_average k _ f n,avgConst]
    exact le_rfl

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

def binMean (n : ℕ) (f : ℕ → ℚ) :=
  ∑ i ∈ range (n+1), (n.choose i : ℚ) *
    ((1 / (Event.width k : ℚ)) ^ i * (1 - 1 / (Event.width k : ℚ)) ^ (n-i) * f i)

theorem roots_cover {K : Type} (hj : j < 44)
    (nodes : ℕ → K → Finset (Sample n j)) (cap : ℕ → K → ℚ)
    (carry : ℕ → K → Sample n j → ℚ) (one : ∀ t b d, 1 ≤ carry t b d)
    (endAt : ∀ b d, carry (j+1) b d = 1)
    (leaf : ∀ b, (∑ d ∈ nodes (j+1) b, atomMass d) ≤ cap (j+1) b)
    (step : ∀ t < j+1, ∀ b, ∃ B : Finset (K × ℚ),
      (∀ c ∈ B, 0 ≤ c.2) ∧
      (∀ d ∈ nodes t b, ∃ c ∈ B, d ∈ nodes (t+1) c.1 ∧
        sampleFee k t d * carry t b d ≤ c.2 * carry (t+1) c.1 d) ∧
      (∑ c ∈ B, c.2 * cap (t+1) c.1) ≤ cap t b)
    (root : Seed n → K) (f : ℕ → ℚ) (nn : ∀ i, 0 ≤ f i)
    (start : ∀ d ∈ samples k p n j, d ∈ nodes 0 (root (seedOf k d.1 d.2.1)))
    (init : ∀ s, cap 0 (root s) =
      boxMass (seedCell k j s).target (seedCell k j s).lane * f s.2.card) :
    avg (fun x => avg (fun y : Bucket n => payments k p j x y)) ≤ binMean k n f := by
  let : DecidableEq K := Classical.typeDecidableEq _
  let B := (samples k p n j).image (fun d => seedOf k d.1 d.2.1)
  have h (d : Sample n j) (hd : d ∈ samples k p n j) :
      ∃ b ∈ B.image root, d ∈ nodes 0 b :=
    ⟨_,mem_image_of_mem root (mem_image_of_mem _ hd),start d hd⟩
  refine (sample_cover k p hj nodes cap carry one endAt leaf step (B.image root) h).trans ?_
  refine le_trans ?_ (seed_sum k j B f nn)
  simp_rw [←init]
  have nn0 (s : Seed n) : 0 ≤ cap 0 (root s) := by
    rw [init]
    unfold boxMass
    exact mul_nonneg (mul_nonneg (probNN _) (prod_nonneg fun i _ => probNN _)) (nn _)
  have pay := sum_cover (B.image root) B (fun s => {root s}) (cap 0)
    (fun s _ => cap 0 (root s)) (fun s _ _ _ => nn0 s) (by
      intro b hb
      obtain ⟨s,m,rfl⟩ := mem_image.mp hb
      exact ⟨s,m,mem_singleton_self _,le_rfl⟩)
  simpa only [sum_singleton] using pay

end Ranked
end StopCover
end
noncomputable section
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
set_option maxHeartbeats 2400000
namespace StopCover
namespace Ranked
variable {n j : ℕ} (k : Fin 3) (p : Profile)
open CensusDp
set_option maxRecDepth 6000

structure Node (n j : ℕ) where
  cell : Cell n j
  live : Finset (Fin n)
  pair : Option (Bool → Fin n)
  history : Hist

def rootNode (j : ℕ) (s : Seed n) : Node n j :=
  ⟨seedCell k j s,s.2,none,initialHistory s.2.card⟩

variable (ok : ℕ → Node n j → Sample n j → Prop)

def members (t : ℕ) (b : Node n j) :=
  (samples k p n j).filter fun d => withinCell t b.cell d ∧ ok t b d

def capacity (V : ℕ → Hist → ℚ) (t : ℕ) (b : Node n j) :=
  boxMass b.cell.target b.cell.lane * (if t ≤ j then V t b.history else 1)

def pairSet (q : Option (Bool → Fin n)) :=
  univ.filter fun i => ∃ r, q = some r ∧ ∃ b, r b = i

def carryAt (t : ℕ) (b : Node n j) (d : Sample n j) :=
  if t ≤ j then ∏ i ∈ pairSet b.pair, debitAt k d.1 d.2.1 d.2.2.1 t i else 1

theorem carry_one (t : ℕ) (b : Node n j) (d : Sample n j) : 1 ≤ carryAt k t b d := by
  unfold carryAt
  split
  · exact one_le_prod fun i _ => debit_one _ _ _ _ _ _
  · exact le_rfl

theorem carry_end (b : Node n j) (d : Sample n j) : carryAt k (j+1) b d = 1 := by
  simp [carryAt]

def Contracts (V : ℕ → Hist → ℚ) (t : ℕ) (b : Node n j) : Prop :=
  ∃ B : Finset (Node n j × ℚ),
    (∀ c ∈ B, 0 ≤ c.2) ∧
    (∀ d ∈ members k p ok t b,
      ∃ c ∈ B, d ∈ members k p ok (t+1) c.1 ∧
        sampleFee k t d * carryAt k t b d ≤ c.2 * carryAt k (t+1) c.1 d) ∧
    (∑ c ∈ B, c.2 * capacity V (t+1) c.1) ≤ capacity V t b

theorem node_cover (hj : j < 44) (V : ℕ → Hist → ℚ) (nn : ∀ t h, 0 ≤ V t h)
    (start : ∀ d ∈ samples k p n j, ok 0 (rootNode k j (seedOf k d.1 d.2.1)) d)
    (step : ∀ t ≤ j, ∀ b, Contracts k p ok V t b) :
    avg (fun x => avg (fun y : Bucket n => payments k p j x y)) ≤
      binMean k n (fun i => V 0 (initialHistory i)) := by
  refine roots_cover k p hj (members k p ok) (capacity V)
    (carryAt k) (carry_one k) (carry_end k) ?_
    (fun t ht b => step t (Nat.le_of_lt_succ ht) b)
    (rootNode k j) _ (fun _ => nn _ _) ?_ ?_
  · intro b
    simp only [capacity,Nat.not_succ_le_self,if_false,mul_one]
    exact leaf_bound k p _ b.cell (fun _ m => (mem_filter.mp m).1)
      (fun _ m => (mem_filter.mp m).2.1)
  · intro d hd
    exact mem_filter.mpr ⟨hd,seed_start k d,start d hd⟩
  · intro s
    simp [capacity,rootNode]

end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
