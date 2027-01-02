import Alias29ColumnHiddenRun
import Alias29ColumnSignal
namespace Short2755.Primary.RootGame.Alias29.External.Stopped
open Windows RateAudit Counter92
open OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open _root_.Alias29.TableRun
open Projection
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 5200
section
section
variable {Msg D : Type} [DecidableEq Msg] [Fintype Msg] [Inhabited D]
    (g : Game D) (d : ProbComp (Option D))
    (A : Adv Salt Msg D) (q L : Nat) (w : Row)
variable (fee : Disc Msg D → ℕ → ℝ≥0∞)
def chargeAt (z : Disc Msg D × ℕ) :=
  if signal g z.1 then (1:ℝ≥0∞) else fee {z.1 with otherBad := false} z.2
def chargeTables :=
  expectedValue (tab (fun (_ : Msg) => (config g).r0Dist)) fun r =>
    expectedValue (tab (fun _ => d)) fun T => chargeAt g fee (erun (config g) r T A q L emptyCore)
def atCount (s : St Salt Msg D) := fee {s.core with otherBad := false}
def paidAt : Aux D Msg := fun b e =>
  compress (runO (config g) A q L (initSt b e)) (atCount fee)
def CountFixed (b e : List D) := Witness (price g (b++e)) q
  (expectedValue (runO (config g) A q L (initSt b e))
    (fun z => if seenMain g.covered (b++e) z.1 then 1 else atCount fee z.1 z.2))
variable (small : ∀ c n, fee c n ≤ 1)
include small in
theorem chargeTables_le (e : 𝒮[accDist (config g)] = 𝒮[d]) :
    chargeTables g d A q L fee ≤ jointValue g A q L w (paidAt g A q L fee) := by
  unfold chargeTables
  rw [countedEV _ _ e A q L w.cap (chargeAt g fee) (fun _ _ _ => rfl)]
  unfold jointValue
  apply expectedValue_mono
  intro b
  apply expectedValue_mono
  intro a
  unfold joint paidAt
  rw [←count_reduce _ A q L (initSt b a) (atCount fee) (fun _ n => small _ n)
    (fun t => detBad g.covered t.core)]
  apply expectedValue_mono
  intro z
  unfold chargeAt
  by_cases h : signal g z.1.core
  · rw [if_pos h,if_pos (show detBad g.covered z.1.core from Or.inr h)]
  rw [if_neg h]
  split
  · exact small _ _
  · exact le_rfl

def countedComparison (small : ∀ c n, fee c n ≤ 1) (e : 𝒮[accDist (config g)] = 𝒮[d])
    (fixed : ∀ b e : List D, b.length = L → e.length = w.cap → CountFixed g A q L fee b e) :
    Comparison g A q L w (chargeTables g d A q L fee) where
  aux := paidAt g A q L fee
  small b a t := compress_le _ _ (fun _ n => small _ n) t
  cover := chargeTables_le g d A q L w fee small e
  fixed := by
    intro b a hb ha
    unfold Fixed main paidAt
    rw [←count_reduce _ A q L (initSt b a) (atCount fee) (fun _ n => small _ n)
      (seenMain g.covered (b++a))]
    exact fixed b a hb ha
#print axioms countedComparison
end

def trivialLaw : Law Unit := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
theorem trivialEV (f : Unit → ℚ) : trivialLaw.ev f = f () := by simp [Law.ev,trivialLaw]
variable (x : ℚ) (lo : floorQ ≤ x) (hi : x ≤ 1)
include lo hi in
theorem decay : 0 ≤ 1-(x-floorQ) ∧ 1-(x-floorQ) ≤ 1 := by
  have h : 0 ≤ floorQ := by decide +kernel
  constructor <;> linarith
def idealFrame (lo : floorQ ≤ x) (hi : x ≤ 1) (i : ℕ) : Frame Unit where
  alarm _ := floorQ*i
  surv _ := (1-(x-floorQ))^i
  interval _ := ⟨pow_nonneg (decay x lo hi).1 _,pow_le_one₀ (decay x lo hi).1 (decay x lo hi).2⟩
def idealHistory (lo : floorQ ≤ x) (hi : x ≤ 1) (q : ℕ) : History trivialLaw x q where
  frame := idealFrame x lo hi
  initial := by rw [trivialEV]; simp [idealFrame]
  clean := by rw [trivialEV]; simp [idealFrame]
  step i _ := {
    g := fun _ => floorQ
    h := fun _ => x-floorQ
    hidden := fun _ => le_rfl
    total := fun _ => by linarith
    guesses := by simp only [trivialEV,idealFrame,Nat.cast_add,Nat.cast_one]; apply le_of_eq; ring
    outputs := by simp only [trivialEV,idealFrame,pow_succ]; apply le_of_eq; ring }
def directWitness (lo : floorQ ≤ x) (hi : x ≤ 1) (q : ℕ) (a : ℝ≥0∞)
    (e : a ≤ ENNReal.ofReal (Stopped.cost x q:ℝ)) : Witness x q a where
  S := Unit
  finite := inferInstance
  law := trivialLaw
  hist := idealHistory x lo hi q
  reward _ := Stopped.cost x q
  covers := by rw [trivialEV];exact e
  terminal _ := le_rfl
include lo hi in
theorem assignFloor (q n : ℕ) (h : n ≤ q) : Stopped.cost x (q-n) + floorQ*n ≤ Stopped.cost x q := by
  have e := pow_le_pow_of_le_one (decay x lo hi).1 (decay x lo hi).2 (Nat.sub_le q n)
  unfold Stopped.cost
  rw [Nat.cast_sub h]
  linarith
#check rates
#print config
#check otherStep_phi_le
#check runO
#print axioms directWitness
#print axioms assignFloor
end

section
def allowance (x : ℚ) (n : ℕ) := ENNReal.ofReal (Stopped.cost x n:ℝ)
def unused (x : ℚ) := tailWeight (x-floorQ)
variable {x : ℚ} (lo : floorQ ≤ x) (hi : x ≤ 1)
theorem floor_nonneg : 0 ≤ floorQ := by decide +kernel
include lo hi in
theorem budget_split (n : ℕ) :
    allowance x n = ENNReal.ofReal ((floorQ*n:ℚ):ℝ) + hitWeight (x-floorQ) n := by
  unfold allowance Stopped.cost hitWeight
  rw [Rat.cast_add,ENNReal.ofReal_add (Rat.cast_nonneg.mpr (mul_nonneg floor_nonneg (Nat.cast_nonneg _)))
    (Rat.cast_nonneg.mpr (sub_nonneg.mpr (pow_le_one₀ (decay x lo hi).1 (decay x lo hi).2)))]
include lo hi in
theorem covers_all (n : ℕ) : 1 ≤ allowance x n + unused x n := by
  rw [budget_split lo hi,add_assoc,unused,
    (Counter92.weights (sub_nonneg.mpr lo) (show x-floorQ ≤ 1 by linarith [floor_nonneg]) n).1]
  exact le_add_left le_rfl
include lo hi in
theorem budget_next (n : ℕ) :
    allowance x n + unused x n * ENNReal.ofReal (x:ℝ) ≤ allowance x (n+1) := by
  have p := floor_nonneg
  have u := decay x lo hi
  unfold allowance unused tailWeight
  rw [←ENNReal.ofReal_mul (Rat.cast_nonneg.mpr (pow_nonneg u.1 n)),
      ←ENNReal.ofReal_add (Rat.cast_nonneg.mpr (bounds lo hi n).1)
        (mul_nonneg (Rat.cast_nonneg.mpr (pow_nonneg u.1 n)) (Rat.cast_nonneg.mpr (p.trans lo)))]
  apply ENNReal.ofReal_le_ofReal
  rw [←Rat.cast_mul,←Rat.cast_add]
  have a : Stopped.cost x n + (1-(x-floorQ))^n*x ≤ Stopped.cost x (n+1) := by
    unfold Stopped.cost
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    have e : (1-(x-floorQ))^n ≤ 1 := pow_le_one₀ u.1 u.2
    linarith only [mul_nonneg p (sub_nonneg.mpr e)]
  exact (Rat.cast_le (K:=ℝ)).mpr a

include lo hi in
theorem carry_step {A : Type} (dist : ProbComp A) (p f : A → ℝ≥0∞) (n : ℕ)
    (pay : expectedValue dist p ≤ ENNReal.ofReal (x:ℝ))
    (step : ∀ t, f t ≤ allowance x n + unused x n * p t) :
    expectedValue dist f ≤ allowance x (n+1) := by
  apply (expectedValue_mono dist step).trans
  rw [expectedValue_add,ev_const,ev_const_mul]
  exact (add_le_add le_rfl (mul_le_mul' le_rfl pay)).trans (budget_next lo hi n)
#print axioms carry_step
end

variable {Msg D : Type} [DecidableEq Msg]
variable (g : Game D) (C : List D) (fee : Disc Msg D → ℕ → ℝ≥0∞)
def dueCount (j : ℕ) (t : St Salt Msg D × ℕ) :=
  if seenMain g.covered C t.1 then (1:ℝ≥0∞) else atCount fee t.1 (j+t.2)
variable (small : ∀ c n, fee c n ≤ 1)
variable (paid : ∀ c n, fee c n ≤ allowance (price g C) n)
include small in
theorem dueCount_le (j : ℕ) (t : St Salt Msg D × ℕ) : dueCount g C fee j t ≤ 1 := by
  unfold dueCount
  split
  · exact le_rfl
  · exact small _ _
include paid in
theorem clearCount (j q : ℕ) (s : St Salt Msg D) (ok : ¬seenMain g.covered C s) :
    dueCount g C fee j (s,0) ≤ allowance (price g C) (q+j) := by
  obtain ⟨lo,hi,_⟩ := rates g C
  rw [dueCount,if_neg ok,Nat.add_zero]
  refine (paid _ _).trans ?_
  induction q with
  | zero => rw [Nat.zero_add]
  | succ q ih =>
    rw [Nat.succ_add]
    exact ih.trans (le_self_add.trans (budget_next lo hi _))
theorem silent (o : g.oth = pure false) (s : St Salt Msg D) : otherStep (config g) s = pure s := by
  have h : (config g).oth = pure false := o
  rw [otherStep,h,pure_bind,Bool.or_false]
#print axioms clearCount
#print axioms silent
end
end Short2755.Primary.RootGame.Alias29.External.Stopped
