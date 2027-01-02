import Uniform2754ChainRepairLedger
import Uniform2754ChainRepairPass
import Uniform2754ChainRepairCensus
import Uniform2754ChainRepairNested
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
variable {q z : ℕ} {S : Fin n → Finset Seed} {t : Tape} {c : Roles n}

def charges (B : ℕ) (T : Finset (Fin n)) (t : Tape) (f : EndQuote n) :=
  ∀ D j, ∃ W : ↥T → Bool → ℚ,
    (∀ i, Flex.Input play (goal B t) (selectedSeeds (goal B t) D T j i) (orient T j i) (W i)) ∧
    singlePay D T j W ≤ f D j

theorem linked (h : B≤44) {f : EndQuote n} (u : charges B c.T t f) :
    avg (fun v => pass28 q z B v t c S) ≤ avg (fun v => both q z B v t c S f) := by
  rw [averageEarlier c.T]
  apply avgMono; intro v
  let m := fun (R : Paired.Ranks ↥c.T) D j => renewCount B D c.T j (switchRanks c.T v R) t
  have e (R : Paired.Ranks ↥c.T) :
      pass28 q z B (switchRanks c.T v R) t c S=both q z B v t c S (m R) :=
    bothSwitch R q z B v t c S (m R)
  simp_rw [e]
  rw [bothAverage m]
  apply bothMono
  intro D j
  obtain ⟨W,d,g⟩ := u D j
  exact (forcedMean (v:=v) h d).trans g

def priced (q z n B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ R : Finset (Roles n),(∀ c∈R,c.support=U) →
    ∃ f : Roles n → Tape → EndQuote n,
      (∀ c∈R,∀ t,charges B c.T t (f c t)) ∧
      (∑ c∈R,avg (fun t => avg (fun v => both q z B v t c (pool B U) (f c t))) *
        c.fee q z B)/(2^46:ℚ)^n ≤ C U.card * U.card.factorial

theorem pricedCeiling {C : ℕ → ℚ} (l : B=28 ∨ B=32) (p : priced q z n B C) :
    Plan.repairedCeiling q z n k B C := by
  apply stagedCeiling l
  intro U R m
  obtain ⟨f,h,z0⟩ := p U R m
  refine le_trans ?_ z0
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun c h' => mul_le_mul_of_nonneg_right ?_ (c.nonneg _ _ _)
  rw [avgSwap]
  exact avgMono fun t => linked (by omega) (h c h' t)
#print axioms pricedCeiling
end Coins
end

section
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
variable {q z : ℕ} {E : ℕ → ℕ → ℚ} {t : Tape} {v : DrawRanks n}
    {U : Finset (Fin n)} {c : Roles n}

def row32 (q z : ℕ) (E : ℕ → ℕ → ℚ) (c : Roles n) (v : DrawRanks n)
    (a : Fin n → Credit) (K : Option (Finset (Fin n))) :=
  ∑ r∈(menu q z 32 v c.D c.ys.2).filter (fun r => ∀ k,K=some k → k=first r),
    endPayment c.T (final r) (billStep 32 a r c.ys.2) E

def rowCharge (q z B : ℕ) (E : ℕ → ℕ → ℚ) (c : Roles n) (v : DrawRanks n) :=
  if B=28 then
    ∑ p∈(menu q z 28 v c.A c.ys.1).filter (fun p => ∀ k,(none : Option (Finset (Fin n)))=some k → k=first p),
      row32 q z E c v (billStep 28 (blankBill n) p c.ys.1) (some (final p))
  else if c.A=∅ ∧ c.ys.1=[] then row32 q z E c v (blankBill n) none else 0

theorem engine (h : B≤44) (k : correct n E) (a : c.support=U) :
    both q z B v t c (pool B U) (finalRate B c.T v t) ≤ rowCharge q z B E c v := by
  unfold both rowCharge sumGate row32
  split
  · refine sum_le_sum fun p hp => sum_le_sum fun r hr => ?_
    exact twoPrice h k a (mem_filter.mp (mem_filter.mp hp).1).1
      (mem_filter.mp (mem_filter.mp hr).1).1 ((mem_filter.mp hr).2 _ rfl)
  split
  · rename_i m
    exact sum_le_sum fun r hr => onePrice h k a m (mem_filter.mp (mem_filter.mp hr).1).1
  exact le_rfl

theorem rowsBound (h : B≤44) (k : correct n E) (a : c.support=U) :
    avg (fun v => pass28 q z B v t c (pool B U)) ≤ avg (rowCharge q z B E c) := by
  rw [averageEarlier c.T]
  apply avgMono;intro v
  let m := fun (R : Paired.Ranks ↥c.T) D j => renewCount B D c.T j (switchRanks c.T v R) t
  have e (R : Paired.Ranks ↥c.T) :
      pass28 q z B (switchRanks c.T v R) t c (pool B U)=both q z B v t c (pool B U) (m R) :=
    bothSwitch R q z B v t c (pool B U) (m R)
  simp_rw [e]
  rw [bothAverage m]
  exact engine h k a

def scalar (q z n B : ℕ) (C : ℕ → ℚ) (E : ℕ → ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ R : Finset (Roles n),(∀ c∈R,c.support=U) →
    (∑ c∈R,avg (rowCharge q z B E c) * c.fee q z B)/(2^46:ℚ)^n ≤ C U.card * U.card.factorial

theorem scalarCeiling {C : ℕ → ℚ} (l : B=28 ∨ B=32) (m : correct n E)
    (u : scalar q z n B C E) : Plan.repairedCeiling q z n k B C := by
  apply stagedCeiling l
  intro U R h
  refine le_trans ?_ (u U R h)
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun c j => mul_le_mul_of_nonneg_right ?_ (c.nonneg _ _ _)
  rw [avgSwap,←avgConst (A:=Tape) (avg (rowCharge q z B E c))]
  exact avgMono fun _ => rowsBound (by omega) m (h c j)
#print axioms scalarCeiling
end Coins
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
namespace Credit
variable {r : Run} {t : Option Wide.Ticket} {c : Credit} {M : ℚ}
def clean (c : Credit) := ∀ b,0 ≤ c.fee b

theorem cleanFresh : clean fresh := by intro b;unfold fee;positivity

theorem pinLow (h : 0 ≤ M) (s : ℕ) (t : Wide.Ticket) (b : Bool) :
    0 ≤ markedFee s t M b := by
  unfold markedFee tenth;split <;> positivity

theorem doneLow (h : 0 ≤ M) (s : ℕ) (r : Run) : clean (done s r M) := by
  intro e
  unfold done
  split
  · exact div_nonneg h (by positivity)
  cases e
  · exact div_nonneg h (by positivity)
  exact div_nonneg (div_nonneg h (by positivity)) (by positivity)

theorem faceBound (h : c.clean) : 0 ≤ c.face ∧ c.face ≤ c.fee true := by
  cases c with
  | fresh | center => exact ⟨h true,le_rfl⟩
  | gone | pin => exact ⟨le_rfl,h true⟩

theorem cleanMove (h : c.clean) (s : ℕ) (r : Run) (t : Option Wide.Ticket) :
    clean (move s c r t) := by
  unfold move
  split
  · exact doneLow (faceBound h).1 _ _
  cases t with
  | none => exact h
  | some y => exact pinLow (h true) s y

def bill (s : ℕ) (r : Run) (t : Option Wide.Ticket) (used : Bool) :=
  (move s (center 1) r t).fee used

def debit (r : Run) (t : Option Wide.Ticket) (used : Bool) :=
  decide (r≠.dark) || t.isSome || used

theorem billNN (s : ℕ) (r : Run) (t : Option Wide.Ticket) (used : Bool) :
    0 ≤ bill s r t used :=
  cleanMove (c:=center 1) (fun _ => zero_le_one) s r t used

theorem doneScale (s : ℕ) (r : Run) (M : ℚ) (b : Bool) :
    (done s r M).fee b = M * (done s r 1).fee b := by
  unfold done
  split <;> cases b <;> simp only [fee,directMass,again,if_true,Bool.false_eq_true,if_false] <;> ring

theorem pinScale (s : ℕ) (t : Wide.Ticket) (M : ℚ) (b : Bool) :
    markedFee s t M b=M*markedFee s t 1 b := by
  unfold markedFee tenth;split <;> ring

theorem transfer (s : ℕ) (b : Bool) (h : c.clean) :
    (move s c r t).fee b ≤ c.fee (debit r t b) * bill s r t b := by
  by_cases d : r≠.dark
  · unfold bill debit move
    rw [if_pos d,if_pos d,decide_eq_true d,Bool.true_or,Bool.true_or,doneScale]
    exact mul_le_mul_of_nonneg_right (faceBound h).2 (doneLow zero_le_one _ _ _)
  have m := not_not.mp d
  subst r
  cases t with
  | none => change c.fee b ≤ c.fee b * 1;rw [mul_one]
  | some y => exact le_of_eq (pinScale s y (c.fee true) b)
#print axioms transfer
end Credit
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
