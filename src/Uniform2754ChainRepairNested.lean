import Uniform2754ChainRepairRefill
import Uniform2754ChainRepairWindowed
import Uniform2754ChainRepairClosing
import Uniform2754ChainRepairWeave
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
variable {v : DrawRanks n} {t : Tape} {q z : ℕ} {S : Fin n → Finset Seed}
def sumGate (q z B s : ℕ) (v : DrawRanks n) (t : Tape) (S : Fin n → Finset Seed)
    (A : Finset (Fin n)) (Y : Wide.Repair.Offer (Fin n)) (K : Option (Finset (Fin n)))
    (f : (Fin n → Finset Seed) → Finset (Fin n) → ℚ) :=
  ∑ r∈(menu q z s v A Y).filter (fun r => ∀ k,K=some k → k=first r),
    f (sieve S (gate (goal B t) s A Y r)) (final r)

def mass (S : Fin n → Finset Seed) (p : Bonus n → (Fin n → Seed) → Prop) :=
  avg (fun b => ∑ x∈Fintype.piFinset S,Masks.ind (p b x))

theorem avgLinear {I J : Type} [Fintype J] (R : Finset I) (f : I → J → ℚ) :
    avg (fun j => ∑ i∈R,f i j)=∑ i∈R,avg (f i) := by
  simp only [avg,←sum_div];rw [sum_comm]

theorem branch (p : Bonus n → (Fin n → Seed) → Prop)
    (g : Finset (Fin n) → Bonus n → (Fin n → Seed) → Prop)
    (A : Finset (Fin n)) (Y : Wide.Repair.Offer (Fin n)) (K : Option (Finset (Fin n)))
    (l : s≤32) (h : B≤44)
    (u : ∀ b x,p b x → block q z s (refresh v b) (play ∘ shifts b x) (goal B (shift b t)) A Y ∧
      (∀ k,K=some k → k=central (play ∘ shifts b x) (goal B (shift b t)) s A) ∧
      g (central (play ∘ shifts b x) (goal B (shift b t)) (s+4) A) b x) :
    mass S p ≤ sumGate q z B s v t S A Y K (fun D j => mass D (g j)) := by
  let R := (menu q z s v A Y).filter (fun r => ∀ k,K=some k → k=first r)
  let f := gate (goal B t) s A Y
  let P := fun r b => ∑ x∈Fintype.piFinset (sieve S (f r)),Masks.ind (g (final r) b x)
  change _ ≤ ∑ r∈R,avg (P r)
  rw [←avgLinear R P]
  apply avgMono
  intro b
  have bound : jointCount S (p b) ≤ ∑ r∈R,jointCount (sieve S (f r)) (g (final r) b) := by
    refine splitCount S _ R f (fun r => g (final r) b) ?_
    intro x m
    obtain ⟨a,j,k⟩ := u b x m
    obtain ⟨r,w,u0,u1,u2⟩ := freshChoice l h a
    exact ⟨r,mem_filter.mpr ⟨w,fun y e => (j y e).trans u1⟩,u0,by rw [←u2];exact k⟩
  simpa only [P,Masks.ind,sum_boole,jointCount,Nat.cast_sum] using
    (Nat.cast_le.mpr bound : (jointCount S (p b):ℚ) ≤ _)
#print axioms branch
end Coins
end

variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
section
section
def suffixCheck (q z B : ℕ) (v : DrawRanks n) (t : Tape) (c : Roles n)
    (k : Option (Finset (Fin n))) (b : Bonus n) (x : Fin n → Seed) :=
  (∀ j,k=some j → j=central (play ∘ shifts b x) (goal B (shift b t)) 32 c.D) ∧
  block q z 32 (refresh v b) (play ∘ shifts b x) (goal B (shift b t)) c.D c.ys.2 ∧
  terminalTrial B c.T (central (play ∘ shifts b x) (goal B (shift b t)) 36 c.D) v t b.1 x b.2

def pass32 (q z B : ℕ) (v : DrawRanks n) (t : Tape) (c : Roles n)
    (S : Fin n → Finset Seed) (k : Option (Finset (Fin n))) :=
  sumGate q z B 32 v t S c.D c.ys.2 k (fun D j => renewCount B D c.T j v t)

theorem price32 (h : B≤44) (q z : ℕ) (v : DrawRanks n) (t : Tape) (c : Roles n)
    (S : Fin n → Finset Seed) (k : Option (Finset (Fin n))) :
    mass S (suffixCheck q z B v t c k) ≤ pass32 q z B v t c S k := by
  refine branch _ (fun j b x => terminalTrial B c.T j v t b.1 x b.2) c.D c.ys.2 k
    (s:=32) (q:=q) (z:=z) (v:=v) (t:=t) (by decide) h ?_
  exact fun b x u => ⟨u.2.1,u.1,u.2.2⟩

def pass28 (q z B : ℕ) (v : DrawRanks n) (t : Tape) (c : Roles n) (S : Fin n → Finset Seed) :=
  if B=28 then sumGate q z B 28 v t S c.A c.ys.1 none (fun D j => pass32 q z B v t c D (some j))
  else if c.A=∅ ∧ c.ys.1=[] then pass32 q z B v t c S none else 0

theorem price28 (h : B≤44) (q z : ℕ) (v : DrawRanks n) (t : Tape) (c : Roles n)
    (S : Fin n → Finset Seed) :
    mass S (fun b => retest q z B v t b c) ≤ pass28 q z B v t c S := by
  unfold pass28
  split
  · rename_i eq
    refine le_trans (branch _ (fun j => suffixCheck q z B v t c (some j)) c.A c.ys.1 none
      (s:=28) (q:=q) (z:=z) (v:=v) (t:=t) (by decide) h ?_) ?_
    · intro b x u
      have m := u.first
      rw [if_pos eq] at m
      exact ⟨m.1,fun _ e => by contradiction,
        fun _ e => (Option.some.inj e).symm.trans m.2,u.second,u.next,u.finish⟩
    unfold sumGate
    exact sum_le_sum fun _ _ => price32 h _ _ _ _ _ _ _
  rename_i eq
  split
  · refine le_trans ?_ (price32 h q z v t c S none)
    apply avgMono; intro b
    apply sum_le_sum; intro x _
    have u : retest q z B v t b c x → suffixCheck q z B v t c none b x :=
      fun j => ⟨fun _ e => by contradiction,j.second,j.next,j.finish⟩
    unfold Masks.ind
    split_ifs <;> first | exact le_rfl | exact zero_le_one | tauto
  rename_i bad
  have empty (b : Bonus n) (x : Fin n → Seed) : ¬retest q z B v t b c x := by
    intro u
    have e := u.first
    rw [if_neg eq] at e
    exact bad e
  simp [mass,Masks.ind,empty,avg]
#print axioms price28
end

theorem avgBudget {I V T : Type} [Fintype V] [Fintype T] (R : Finset I) (D : ℚ)
    (fee : I → ℚ) (F : V → T → I → ℚ) :
    avg (fun v => avg (fun t => (∑ i∈R,F v t i * fee i)/D)) =
      (∑ i∈R,avg (fun v => avg (fun t => F v t i)) * fee i)/D := by
  have scale {A : Type} [Fintype A] (f : A → ℚ) (d : ℚ) :
      avg (fun a => f a * d) = avg f * d := by rw [avg,avg,←sum_mul];ring
  have e (v : V) := avgLinear R (fun i t => F v t i * fee i)
  have p := avgLinear R (fun i v => avg (fun t => F v t i) * fee i)
  simp only [scale] at e p
  simp only [div_eq_mul_inv,scale,e,p]

def staged (q z n B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ R : Finset (Roles n),(∀ c∈R,c.support=U) →
    (∑ c∈R,avg (fun v => avg (fun t => pass28 q z B v t c (pool B U))) * c.fee q z B)/(2^46:ℚ)^n
      ≤ C U.card * U.card.factorial

theorem stagedCeiling {q z : ℕ} {C : ℕ → ℚ} (l : B=28 ∨ B=32) (h : staged q z n B C) :
    Plan.repairedCeiling q z n k B C := by
  apply roleCeiling l
  intro U R m
  rw [avgBudget R _ (fun c => c.fee q z B)
    (fun v t c => ((batches q z B U v t c).card:ℚ))]
  refine le_trans ?_ (h U R m)
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (c.nonneg _ _ _)
  rw [renewTests q z B U c (by omega)]
  exact avgMono fun v => avgMono fun t => price28 (by omega) _ _ v t c _
#print axioms stagedCeiling
end

abbrev EndQuote (n : ℕ) := (Fin n → Finset Seed) → Finset (Fin n) → ℚ

def both (q z B : ℕ) (v : DrawRanks n) (t : Tape) (c : Roles n)
    (S : Fin n → Finset Seed) (f : EndQuote n) :=
  if B=28 then sumGate q z B 28 v t S c.A c.ys.1 none (fun D j =>
     sumGate q z B 32 v t D c.D c.ys.2 (some j) f)
  else if c.A=∅ ∧ c.ys.1=[] then sumGate q z B 32 v t S c.D c.ys.2 none f else 0

theorem bothMono {q z B : ℕ} {v : DrawRanks n} {t : Tape} {c : Roles n}
    {S : Fin n → Finset Seed} {f g : EndQuote n} (h : ∀ D j,f D j ≤ g D j) :
    both q z B v t c S f ≤ both q z B v t c S g := by
  unfold both sumGate
  split
  · exact sum_le_sum fun _ _ => sum_le_sum fun _ _ => h _ _
  split
  · exact sum_le_sum fun _ _ => h _ _
  exact le_rfl

theorem gateAverage {I : Type} [Fintype I] (f : I → EndQuote n) (q z B s : ℕ)
    (v : DrawRanks n) (t : Tape) (S : Fin n → Finset Seed) (A : Finset (Fin n))
    (Y : Wide.Repair.Offer (Fin n)) (K : Option (Finset (Fin n))) :
    avg (fun i => sumGate q z B s v t S A Y K (f i)) =
    sumGate q z B s v t S A Y K (fun D j => avg (fun i => f i D j)) := by
  unfold sumGate
  exact avgLinear _ (fun r i => f i (sieve S (gate (goal B t) s A Y r)) (final r))

theorem bothAverage {I : Type} [Fintype I] (f : I → EndQuote n) (q z B : ℕ)
    (v : DrawRanks n) (t : Tape) (c : Roles n) (S : Fin n → Finset Seed) :
    avg (fun i => both q z B v t c S (f i)) =
      both q z B v t c S (fun D j => avg (fun i => f i D j)) := by
  unfold both
  by_cases l : B=28
  · simp only [if_pos l]
    rw [gateAverage (fun i D j => sumGate q z B 32 v t D c.D c.ys.2 (some j) (f i))]
    simp only [gateAverage f]
  simp only [if_neg l]
  split
  · exact gateAverage f _ _ _ _ _ _ _ _ _ _
  simp [avg]

theorem bothSwitch {T : Finset (Fin n)} (R : Paired.Ranks ↥T)
    (q z B : ℕ) (v : DrawRanks n) (t : Tape) (c : Roles n) (S : Fin n → Finset Seed)
    (f : EndQuote n) :
    both q z B (switchRanks T v R) t c S f = both q z B v t c S f := by
  simp only [both,sumGate,menuSame (s:=28) _ _ _ _ (by decide),
    menuSame (s:=32) _ _ _ _ (by decide)]
#print axioms bothAverage
#print axioms bothSwitch
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
