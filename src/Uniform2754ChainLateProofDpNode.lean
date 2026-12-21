import Uniform2754ChainLateProofDpRoots
import Uniform2754ChainLateProofDpStart
import Uniform2754ChainLateProofDpBackward
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open Reentry.Paired Paths
open scoped Classical
noncomputable section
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

#print axioms node_cover
end Ranked
end StopCover
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
