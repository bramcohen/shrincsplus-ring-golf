import Uniform2754ChainRepairPopulation
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
theorem weightZero {H : Type} (J g : ℕ) (xs : Row H) : 0 ≤ Wide.Repair.weight J g xs := by
  induction xs generalizing g with
  | nil => simp [Wide.Repair.weight]
  | cons t xs ih =>
    obtain ⟨i,t⟩ := t
    rw [Wide.Repair.weight]; split
    · exact zero_le_one
    exact mul_nonneg (le_min zero_le_one (by positivity)) (ih _)

theorem quoteZero {H : Type} (s q z a : ℕ) (ys : Offer H) : 0 ≤ Wide.Repair.quote s q z a ys := by
  induction ys generalizing a with
  | nil => simp [Wide.Repair.quote]
  | cons x ys ih =>
    cases x with
    | nil => rw [Wide.Repair.quote];exact ih _
    | cons p x =>
      obtain ⟨i,t⟩ := p
      rw [Wide.Repair.quote]
      exact mul_nonneg (weightZero _ _ _) (ih _)

theorem Roles.nonneg (c : Roles n) (q z B : ℕ) : 0 ≤ c.fee q z B :=
  mul_nonneg (by split; exact quoteZero _ _ _ _ _;exact zero_le_one) (quoteZero _ _ _ _ _)

theorem fiberSum {P X : Type} [DecidableEq P] (R : Finset P) (D : Finset (P × X))
    (f : P → ℚ) (zero : ∀ p, 0 ≤ f p) (S : P → Finset X)
    (good : ∀ d∈D,d.1∈R ∧ d.2∈S d.1) :
    (∑ d∈D,f d.1) ≤ ∑ p∈R,(S p).card * f p := by
  rw [←sum_fiberwise_of_maps_to (show ∀ d∈D,Prod.fst d∈R from fun d h => (good d h).1)]
  refine sum_le_sum fun p _ => ?_
  have card : (D.filter fun d => d.1=p).card ≤ (S p).card := by
    refine card_le_card_of_injOn Prod.snd ?_ ?_
    · intro d h
      obtain ⟨u,rfl⟩ := mem_filter.mp h
      exact (good _ u).2
    intro a u b v h
    exact Prod.ext ((mem_filter.mp u).2.trans (mem_filter.mp v).2.symm) h
  calc
    _ = ∑ _d∈D.filter (fun d => d.1=p),f p :=
        sum_congr rfl fun d h => congrArg f (mem_filter.mp h).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card) (zero p)
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
def trialCap (q z n B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ D : DrawRanks n → Tape → Finset (Trial n),
    (∀ v t,∀ d∈D v t,acceptable q z B U v t d) →
    avg (fun v => avg (fun t => (∑ d∈D v t,d.1.fee q z B)/(2^46:ℚ)^n)) ≤ C U.card * U.card.factorial

theorem trialEstimate {q z : ℕ} {C : ℕ → ℚ} (h : trialCap q z n B C) : estimate q z n B C := by
  intro U W good
  choose D mem eq using fun v => drawSum (W v) packTrial (fun p => p.fee q z B)
    (fun d => d.1.fee q z B) trialInj (fun _ _ => rfl)
  simp_rw [eq]
  refine h U D ?_
  intro v t d a
  obtain ⟨x,p,u,rfl⟩ := mem v t d a
  exact acceptable_pack (good v (t,x) p u)

theorem trialCeiling {q z : ℕ} {C : ℕ → ℚ} (l : B=28 ∨ B=32) (h : trialCap q z n B C) :
    Plan.repairedCeiling q z n k B C :=
  packetCeiling l (trialEstimate h)
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
theorem coverSets {P X : Type} [DecidableEq X]
    (D : Finset X) (R : Finset P) (f : P → Finset X) (h : ∀ x∈D,∃ p∈R,x∈f p) :
    D.card ≤ ∑ p∈R,(f p).card :=
  (card_le_card (show D ⊆ R.biUnion f from fun x h' => mem_biUnion.mpr (h x h'))).trans card_biUnion_le

variable {X : Type} 
def sieve (S : Fin n → Finset X) (f : Fin n → X → Prop) :=
  fun i => (S i).filter (f i)

theorem within {S : Fin n → Finset X} {f : Fin n → X → Prop} {x : Fin n → X} :
    x ∈ Fintype.piFinset (sieve S f) ↔ x∈Fintype.piFinset S ∧ ∀ i,f i (x i) := by
  simp only [sieve,Fintype.mem_piFinset,mem_filter,forall_and]

def jointCount (S : Fin n → Finset X) (P : (Fin n → X) → Prop) :=
  ((Fintype.piFinset S).filter P).card

theorem splitCount {I : Type} [DecidableEq X] (S : Fin n → Finset X) (P : (Fin n → X) → Prop)
    (R : Finset I) (f : I → Fin n → X → Prop) (g : I → (Fin n → X) → Prop)
    (h : ∀ x,P x → ∃ j∈R,(∀ i,f j i (x i)) ∧ g j x) :
    jointCount S P ≤ ∑ j∈R,jointCount (sieve S (f j)) (g j) := by
  unfold jointCount
  apply coverSets
  intro x m
  obtain ⟨w,b⟩ := mem_filter.mp m
  obtain ⟨j,u,p,q⟩ := h x b
  exact ⟨j,u,mem_filter.mpr ⟨within.mpr ⟨w,p⟩,q⟩⟩
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
def batches (q z B : ℕ) (U : Finset (Fin n)) (v : DrawRanks n) (t : Tape) (c : Roles n) :=
  (Fintype.piFinset (pool B U)).filter fun a => c.Tests q z B v (goal B t) (play ∘ a)

def roleCap (q z n B : ℕ) (C : ℕ → ℚ) :=
  ∀ U : Finset (Fin n),∀ R : Finset (Roles n),
    (∀ c∈R,c.support=U) →
    avg (fun v => avg (fun t => (∑ c∈R,((batches q z B U v t c).card:ℚ)*c.fee q z B)/(2^46:ℚ)^n))
    ≤ C U.card * U.card.factorial

theorem gatherAll {P X V T : Type} [Fintype V] [Fintype T] (D : V → T → Finset (P × X))
    (f : P → Prop) (h : ∀ v t,∀ d∈D v t,f d.1) :
    ∃ R : Finset P,(∀ p∈R,f p) ∧ ∀ v t,∀ d∈D v t,d.1∈R := by
  let _ : DecidableEq P := Classical.typeDecidableEq _
  refine ⟨univ.biUnion fun v => univ.biUnion fun t => (D v t).image Prod.fst,?_,?_⟩
  · intro c j
    obtain ⟨v,_,p⟩ := mem_biUnion.mp j
    obtain ⟨t,_,p⟩ := mem_biUnion.mp p
    obtain ⟨d,m,rfl⟩ := mem_image.mp p
    exact h v t d m
  intro v t d p
  exact mem_biUnion.mpr ⟨v,mem_univ _,mem_biUnion.mpr ⟨t,mem_univ _,mem_image_of_mem _ p⟩⟩

theorem roleTrial {q z : ℕ} {C : ℕ → ℚ} (h : roleCap q z n B C) : trialCap q z n B C := by
  let _ : DecidableEq (Roles n) := Classical.typeDecidableEq _
  intro U D good
  obtain ⟨R,support,mem⟩ := gatherAll D (fun c => c.support=U) (fun v t d m => (good v t d m).1)
  refine le_trans ?_ (h U R support)
  apply avgMono
  intro v
  apply avgMono
  intro t
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine fiberSum R (D v t) (fun c => c.fee q z B) (fun c => c.nonneg _ _ _) (batches q z B U v t) ?_
  intro d p
  have m := good v t d p
  exact ⟨mem v t d p,mem_filter.mpr m.2⟩
theorem roleCeiling {q z : ℕ} {C : ℕ → ℚ} (l : B=28 ∨ B=32) (h : roleCap q z n B C) :
    Plan.repairedCeiling q z n k B C :=
  trialCeiling l (roleTrial h)
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
open PhysicalRanks Paired
variable {A : Finset (Fin n)} {a : Fin n → Contacts.Path} {v : DrawRanks n} {r : Fin n → Run}
    {q z : ℕ} {Y : Wide.Repair.Offer (Fin n)}

def runList4 : Finset Run :=
  ((range 5).image Run.initial ∪ (range 4).image Run.visit ∪
      (range 4).image Run.send ∪ ((range 4) ×ˢ (range 5)).image (fun x => Run.joins x.1 x.2)).filter
    Run.valid

theorem listed4 {j : Run} (h : j.valid) (e : j≠.dark) : j∈runList4 := by
  refine mem_filter.mpr ⟨?_,h⟩
  cases j <;> simp [Run.valid] at * <;> omega

def traces (A : Finset (Fin n)) :=
  Fintype.piFinset fun i => if i∈A then runList4 else {.dark}

def first (r : Fin n → Run) := univ.filter fun i => ((r i).atSlot 0).central=true
def final (r : Fin n → Run) := univ.filter fun i => ((r i).atSlot 3).live=true
def realizes (r : Fin n → Run) (a : Fin n → Contacts.Path) (w : Contacts.Path) (s : ℕ)
    (A : Finset (Fin n)) := ∀ i∈A,Models (a i) w s (r i)
def holes (s : ℕ) (v : DrawRanks n) (A : Finset (Fin n)) (r : Fin n → Run) :=
  ([0,1,2,3] : List (Fin 4)).filter fun d =>
    decide (¬∃ i∈A,digit v.1 (s+d.val) <
      ((r i).atSlot d.val).bid (digit v.1 (s+d.val)) (digit (v.2 i) (s+d.val)))

theorem models4 (h : A ⊆ Wide.busy a w s) : ∃ r∈traces A,realizes r a w s A := by
  choose f g using fun i => classify (a i) w s
  refine ⟨fun i => if i∈A then f i else .dark,Fintype.mem_piFinset.mpr ?_,?_⟩
  · intro i
    by_cases d : i∈A
    · simp only [if_pos d]
      exact listed4 (g i).1 fun e => (mem_filter.mp (h d)).2 (e ▸ g i)
    simp [d]
  intro i hi
  simp only [if_pos hi]
  exact g i

theorem holes_eq (m : realizes r a w s A) : missed a w v A s = holes s v A r := by
  have seen (d : Fin 4) : heard a w v A (s+d.val) ↔ ∃ i∈A,digit v.1 (s+d.val) <
      ((r i).atSlot d.val).bid (digit v.1 (s+d.val)) (digit (v.2 i) (s+d.val)) := by
    unfold heard
    apply exists_congr
    intro i
    refine and_congr_right fun h => ?_
    have e : Reentry.event (a i) w (s+d.val)=(r i).atSlot d.val := (m i h).2 _ d.isLt
    rw [sends,e]
  simp only [missed,holes,seen]

theorem keysets (p : r∈traces A) (m : realizes r a w s A) :
    central a w s A=first r ∧ central a w (s+4) A=final r := by
  have off (i : Fin n) (h : i∉A) : r i=.dark := by
    simpa only [if_neg h, mem_singleton] using Fintype.mem_piFinset.mp p i
  constructor
  · ext i
    simp only [central,first,mem_filter,mem_univ,true_and]
    by_cases h : i∈A
    · rw [and_iff_right h,←(m i h).2 0 (by decide)]
      exact (sameCenter _ _ _ 0).symm
    simp [off i h,h,Run.atSlot,Reentry.Event.central]
  ext i
  simp only [central,final,mem_filter,mem_univ,true_and]
  by_cases h : i∈A
  · rw [and_iff_right h,←(m i h).2 3 (by decide),carry]
    exact (sameCenter _ _ _ 4).symm
  simp [off i h,h,Run.atSlot,Reentry.Event.live]
end Coins
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Coins
variable {A : Finset (Fin n)} {a : Fin n → Contacts.Path} {v : DrawRanks n} {r : Fin n → Run}
    {q z : ℕ} {Y : Wide.Repair.Offer (Fin n)}

def gate (w : Contacts.Path) (s : ℕ) (A : Finset (Fin n)) (Y : Wide.Repair.Offer (Fin n))
    (r : Fin n → Run) (i : Fin n) (x : Seed) :=
   (i∈A → Models (play x) w s (r i)) ∧ ∀ t,(i,t)∈Y.flatten → t.keeps s (play x) w

def menu (q z s : ℕ) (v : DrawRanks n) (A : Finset (Fin n)) (Y : Wide.Repair.Offer (Fin n)) :=
  (traces A).filter fun r => Wide.Repair.schedule s q z (holes s v A r) A Y

theorem classifyBlock {x : Fin n → Seed} (u : block q z s v (play ∘ x) w A Y) :
    ∃ r∈menu q z s v A Y,(∀ i,gate w s A Y r i (x i)) ∧
    central (play ∘ x) w s A=first r ∧ central (play ∘ x) w (s+4) A=final r := by
  obtain ⟨r,p,m⟩ := models4 u.direct
  have h := u.selected
  rw [holes_eq m] at h
  exact ⟨r,mem_filter.mpr ⟨p,h⟩,fun i => ⟨m i,u.marked i⟩,keysets p m⟩

def ends (w : Contacts.Path) (v : DrawRanks n) (T : Finset (Fin n)) (K : Finset (Fin n))
    (x : Fin n → Seed) :=
  K=central (play ∘ x) w 36 T ∧ ∃ l f, Finish w (play ∘ x) v T l f

def tailCount (q z : ℕ) (w : Contacts.Path) (v : DrawRanks n) (S : Fin n → Finset Seed)
    (c : Roles n) (K : Option (Finset (Fin n))) :=
  ∑ r∈(menu q z 32 v c.D c.ys.2).filter (fun r => ∀ k,K=some k → k=first r),
    jointCount (sieve S (gate w 32 c.D c.ys.2 r)) (ends w v c.T (final r))

theorem tailPrice (q z : ℕ) (w : Contacts.Path) (v : DrawRanks n) (S : Fin n → Finset Seed)
    (c : Roles n) (K : Option (Finset (Fin n))) :
    jointCount S (fun x => (∀ k,K=some k → k=central (play ∘ x) w 32 c.D) ∧
      block q z 32 v (play ∘ x) w c.D c.ys.2 ∧
      ends w v c.T (central (play ∘ x) w 36 c.D) x) ≤ tailCount q z w v S c K := by
  unfold tailCount
  refine splitCount S _ _ (gate w 32 c.D c.ys.2) (fun r => ends w v c.T (final r)) ?_
  rintro x ⟨k,h,e⟩
  obtain ⟨r,m,g,f,l⟩ := classifyBlock h
  exact ⟨r,mem_filter.mpr ⟨m,fun j p => (k j p).trans f⟩,g,by rw [←l]; exact e⟩
end Coins
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
