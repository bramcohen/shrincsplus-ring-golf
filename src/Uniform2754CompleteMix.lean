import Uniform2754CompleteRowBins
import Uniform2754OrdinaryHistoryProbeOwnerAxes
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1000000

namespace Coins.Account.CarrierEncode
open Paired PhysicalRanks Paths CarrierPaid Coins.Account.CarrierFits
open Coins.Account.CarrierAlign Coins.Account.CarrierValid Coins.Account.CarrierFirst
open Coins.Account.CarrierEvent
open Forest.Physical.CarrierBridge
variable {n s j B q f : ℕ} {k : Fin 3} {J : Type} [Fintype J]
open Rolling Colors CarrierTapePaid CarrierClose

open CarrierSupply CarrierRolled CarrierAccept

open Seam.PhysicalSum

def occupiedStates : Finset Lane := {.centered,.a,.b,.c,.d}

def bump (l : Lane) (p : Rolling.Census) : Rolling.Census :=
  ⟨takeBit (l=.centered)+p.centers,takeBit (l=.a)+p.a,takeBit (l=.b)+p.b,
    takeBit (l=.c)+p.c,takeBit (l=.d)+p.d⟩

def rise (T : Rolling.Table) (p : Rolling.Census) : ℚ :=
  ∑ l ∈ occupiedStates,T (bump l p)

def degreeRate : ℕ → Rolling.Table → ℚ
  | 0,T => T ⟨0,0,0,0,0⟩
  | k+1,T => degreeRate k (rise T)

def weight (r : ℚ × ℚ) (l : Lane) := if l=.none then r.1 else r.2

def expanded (r : Fin n → ℚ × ℚ) (T : Rolling.Table) :=
  ∑ a ∈ states n, (∏ i,weight (r i) (a i)) * T (census a)

theorem bumpCensus (l : Lane) (a : Lanes n) :
    census (Fin.cons l a : Lanes (n+1)) = bump l (census a) := by
  simp only [census,bump,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]

theorem expandOne (r : Fin (n+1) → ℚ × ℚ) (T : Rolling.Table) :
    expanded r T = (r 0).1 * expanded (fun i : Fin n => r i.succ) T +
      (r 0).2 * expanded (fun i : Fin n => r i.succ) (rise T) := by
  unfold expanded states
  rw [axes,sum_comm,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have e : ({.centered,.a,.b,.c,.d,.none} : Finset Lane) = insert .none occupiedStates := by
    decide
  rw [e,sum_insert (by decide : Lane.none ∉ occupiedStates)]
  simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,bumpCensus]
  have z : bump .none (census a) = census a := by simp [bump,takeBit]
  rw [z]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [weight,if_pos rfl,mul_assoc]
  rw [rise,mul_sum,mul_sum]
  apply sum_congr rfl
  intro l hl
  have ne : l ≠ .none := by rintro rfl; exact (by decide : Lane.none ∉ occupiedStates) hl
  rw [weight,if_neg ne,mul_assoc]

theorem mixNext (L : Rolling.Rates) (T : Rolling.Table) (i : ℕ) :
    Signed.mix L (fun k => degreeRate k (rise T)) i =
      Signed.mix L (fun k => degreeRate k T) (i+1) := by
  induction L generalizing i with
  | nil => rfl
  | cons r L ih => rw [Signed.mix,Signed.mix,ih,ih]

theorem expandMix (r : Fin n → ℚ × ℚ) (T : Rolling.Table) :
    expanded r T = Signed.mix (List.ofFn r) (fun k => degreeRate k T) 0 := by
  induction n generalizing T with
  | zero =>
    simp [expanded,states,census,degreeRate,Signed.mix]
  | succ n ih =>
    rw [expandOne,List.ofFn_succ,Signed.mix,ih,ih,mixNext]

def rawTable (s : ℕ) (L : ℕ → Rolling.Step) (p : Rolling.Census) :=
  (Colors.scale p : ℚ) * rolled L s p

def laneRates (B s : ℕ) (t : Tape) (d : Fin n → ℚ) (S : Fin n → Finset Seed)
    (i : Fin n) : ℚ × ℚ :=
  ((Density.poolAt B s (S i) t false).card,d i * 2^46)

/-- Reduction to a univariate mix, with no enumeration of live flags. -/
theorem rowRate_mix (B s : ℕ) (d : Tape → Fin n → ℚ) (S : Tape → Fin n → Finset Seed)
    (L : ℕ → Rolling.Step) :
    rowRate B s d S L = avg (fun t =>
      Signed.mix (List.ofFn (laneRates B s t (d t) (S t)))
        (fun k => degreeRate k (rawTable s L)) 0) := by
  unfold rowRate
  apply congrArg avg
  funext t
  exact expandMix (laneRates B s t (d t) (S t)) (rawTable s L)

theorem expandedMono {r r' : Fin n → ℚ × ℚ} (T : Rolling.Table) (pos : Rolling.good T)
    (hr : ∀ i, 0 ≤ (r i).1 ∧ 0 ≤ (r i).2)
    (le : ∀ i, (r i).1 ≤ (r' i).1 ∧ (r i).2 ≤ (r' i).2) :
    expanded r T ≤ expanded r' T := by
  apply sum_le_sum
  intro a _
  apply mul_le_mul_of_nonneg_right _ (pos _)
  apply prod_le_prod
  · intro i _
    unfold weight
    split
    · exact (hr i).1
    exact (hr i).2
  intro i _
  unfold weight
  split
  · exact (le i).1
  exact (le i).2

theorem rowRate_cap (B s : ℕ) (d : Tape → Fin n → ℚ) (S : Tape → Fin n → Finset Seed)
    (L : ℕ → Rolling.Step) (r : Fin n → ℚ × ℚ) (F : ℕ → ℚ)
    (nn : ∀ t i, 0 ≤ d t i)
    (rate : ∀ t i, ((Density.poolAt B s (S t i) t false).card : ℚ) ≤ (r i).1 ∧
      d t i * 2^46 ≤ (r i).2)
    (cap : ∀ k ≤ n, degreeRate k (rawTable s L) ≤ F k) :
    rowRate B s d S L ≤ Signed.mix (List.ofFn r) F 0 := by
  have low : Rolling.ok (List.ofFn r) := by
    intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    let t : Tape := fun _ => false
    exact ⟨(Nat.cast_nonneg _).trans (rate t i).1,
      (mul_nonneg (nn t i) (by positivity)).trans (rate t i).2⟩
  refine le_trans ?_ (Signed.mixLe _ low 0 (f:=fun k => degreeRate k (rawTable s L))
    (fun k _ hk => cap k (by simpa using hk)))
  rw [← expandMix, rowRate,← avgConst (A:=Tape) (expanded r (rawTable s L))]
  apply avgMono
  intro t
  exact expandedMono (r:=laneRates B s t (d t) (S t)) (rawTable s L)
    (fun p => mul_nonneg (Nat.cast_nonneg _) (rolledGood L s p))
    (fun i => ⟨Nat.cast_nonneg _,mul_nonneg (nn t i) (by positivity)⟩) (rate t)

#print axioms expandMix
#print axioms rowRate_cap
end Coins.Account.CarrierEncode
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
