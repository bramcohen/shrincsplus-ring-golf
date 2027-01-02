import Uniform2754HighSourceOrbitRankClass
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
open Finset Contacts Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 17500
section
section
section
variable {X Y : Type} [Fintype X] [Fintype Y] (P : RankLaw X) (Q : RankLaw Y)
    {k n : ℕ}
abbrev Population (X Y : Type) (k n : ℕ) := (Fin k → X) × (Fin n → Y)
def misses (b : Population X Y k n) := P.laneMiss b.1 ∩ Q.laneMiss b.2
def byPair (r s : ℕ) (b : Population X Y k n) :=
   (P.laneMass b.1*Masks.ind ((P.laneSurvives b.1).card=r))*
   (Q.laneMass b.2*Masks.ind ((Q.laneSurvives b.2).card=s))
def pairPrice (k n r s : ℕ) (A : WordMask) := P.counts k r A * Q.counts n s A

theorem pairLaw (k n r s : ℕ) (M : WordMask) :
    difference (P.pairPrice Q k n r s) M =
    ∑ b : Population X Y k n,P.byPair Q r s b*Masks.ind (P.misses Q b=M) := by
  rw [←recoverMiss]
  apply congrArg (fun f => difference f M)
  funext A
  rw [pairPrice,P.countEq,Q.countEq,Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl
  intro x _
  rw [mul_sum]
  apply sum_congr rfl
  intro y _
  have test : Masks.ind (A ⊆ P.laneMiss x ∩ Q.laneMiss y) =
      Masks.ind (A ⊆ P.laneMiss x)*Masks.ind (A ⊆ Q.laneMiss y) := by
    by_cases p : A ⊆ P.laneMiss x <;> by_cases q : A ⊆ Q.laneMiss y <;>
      simp [Masks.ind,subset_inter_iff,p,q]
  dsimp only [byPair,misses]
  rw [test]
  ring

def rankCoeff (k n h : ℕ) (M : WordMask) :=
  (∑ r ∈ range (k+1),∑ s ∈ range (n+1),
    if r+s=h then difference (P.pairPrice Q k n r s) M else 0) / n.factorial

def gained (b : Population X Y k n) :=
    (P.laneSurvives b.1).card+(Q.laneSurvives b.2).card

def rankReceipt (h : ℕ) (M : WordMask) (b : Population X Y k n) :=
    P.laneMass b.1*Q.laneMass b.2*Masks.ind (P.gained Q b=h)*Masks.ind (P.misses Q b=M)

theorem sumPair (h : ℕ) (M : WordMask) (b : Population X Y k n) :
    (∑ r ∈ range (k+1),∑ s ∈ range (n+1),
       if r+s=h then P.byPair Q r s b*Masks.ind (P.misses Q b=M) else 0) =
    P.rankReceipt Q h M b := by
  have first : (P.laneSurvives b.1).card∈range (k+1) := by
    simpa using Nat.lt_succ_of_le (card_le_univ (P.laneSurvives b.1))
  have second : (Q.laneSurvives b.2).card∈range (n+1) := by
    simpa using Nat.lt_succ_of_le (card_le_univ (Q.laneSurvives b.2))
  rw [sum_eq_single_of_mem _ first]
  · rw [sum_eq_single_of_mem _ second]
    · simp only [byPair,rankReceipt,gained,Masks.ind,if_true,mul_one]
      by_cases e : (P.laneSurvives b.1).card+(Q.laneSurvives b.2).card=h <;> simp [e]
    intro j _ hj
    simp [byPair,Masks.ind,Ne.symm hj]
  intro j _ hj
  simp [byPair,Masks.ind,Ne.symm hj]
#print axioms pairLaw
#print axioms sumPair
end

variable {X Y : Type} [Fintype X] [Fintype Y] (P : RankLaw X) (Q : RankLaw Y)
    (k n h : ℕ) (M : WordMask)

theorem exactRank :
    P.rankCoeff Q k n h M =
    (∑ b : Population X Y k n,P.rankReceipt Q h M b)/n.factorial := by
  let F := fun (r s : ℕ) (b : Population X Y k n) =>
    if r+s=h then P.byPair Q r s b*Masks.ind (P.misses Q b=M) else 0
  have eq (r s : ℕ) : (if r+s=h then difference (P.pairPrice Q k n r s) M else 0) =
      ∑ b,F r s b := by
    by_cases e : r+s=h <;> simp only [F,e,if_true,if_false,sum_const_zero,pairLaw]
  unfold rankCoeff
  simp_rw [eq]
  have ex (r : ℕ) : (∑ s ∈ range (n+1),∑ b,F r s b) =
      ∑ b,∑ s ∈ range (n+1),F r s b := sum_comm
  simp_rw [ex]
  rw [sum_comm]
  exact congrArg (· / (n.factorial:ℚ)) (sum_congr rfl (fun b _ => sumPair P Q h M b))

theorem nonnegative : 0 ≤ P.rankCoeff Q k n h M := by
  rw [exactRank]
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro b _
  exact mul_nonneg (mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => P.ok _)
    (prod_nonneg fun _ _ => Q.ok _)) (indPos _)) (indPos _)
#print axioms exactRank
#print axioms nonnegative
end

section
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]

def merge (P : RankLaw X) (Q : RankLaw Y) : RankLaw (X ⊕ Y) where
  mass := Sum.elim P.mass Q.mass
  ok := by rintro (x|y); exact P.ok x; exact Q.ok y
  miss := Sum.elim P.miss Q.miss
  live := Sum.elim P.live Q.live

theorem mergeRate (P : RankLaw X) (Q : RankLaw Y) (A : WordMask) (v : Bool) :
    (P.merge Q).rate A v = P.rate A v + Q.rate A v := by
  rw [rate,Fintype.sum_sum_type]
  rfl

def mix (g : I → ℚ) (p : ∀ i,0 ≤ g i) (P : I → RankLaw X) : RankLaw (I × X) where
  mass := fun x => g x.1 * (P x.1).mass x.2
  ok := fun x => mul_nonneg (p _) ((P _).ok _)
  miss := fun x => (P x.1).miss x.2
  live := fun x => (P x.1).live x.2

theorem mixRate (g : I → ℚ) (p : ∀ i,0 ≤ g i) (P : I → RankLaw X)
    (A : WordMask) (v : Bool) :
    (mix g p P).rate A v = ∑ i,g i*(P i).rate A v := by
  rw [rate,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [rate,mul_sum]
  exact sum_congr rfl (fun x _ => mul_assoc _ _ _)
#print axioms mixRate
#print axioms mergeRate
end

variable {X : Type} [Fintype X]
structure Digits (X : Type) [Fintype X] where
  wt : X → ℚ
  ok : ∀ x,0 ≤ wt x
  norm : ∑ x, wt x = 1
  send : X → Fin 4 → Prop

namespace Digits
variable (D : Digits X)
def quiet (a b : ℕ) (A : WordMask) (x : X) :=
   ∀ i∈A,a ≤ i.val → i.val < b → ¬D.send x i
def test (a b : ℕ) (A : WordMask) := ∑ x,D.wt x*Masks.ind (D.quiet a b A x)
def segment (a b : ℕ) (V : WordMask) (live : Bool) : RankLaw X where
  mass := D.wt
  ok := D.ok
  miss := fun x => univ.filter (fun i => i∉V ∧ (a ≤ i.val → i.val < b → ¬D.send x i))
  live := fun _ => live

theorem window (a b : ℕ) (V A : WordMask) (w v : Bool) :
    (D.segment a b V w).rate A v =
      if v=w ∧ Disjoint A V then D.test a b A else 0 := by
  have law (x : X) : (v=true ↔ (D.segment a b V w).live x=true) ∧
      A⊆(D.segment a b V w).miss x ↔ (v=w ∧ Disjoint A V) ∧ D.quiet a b A x := by
    have same : (v=true ↔ (D.segment a b V w).live x=true) ↔ v=w := by
      cases v <;> cases w <;> simp [segment]
    rw [same,disjoint_left]
    constructor
    · rintro ⟨e,h⟩
      exact ⟨⟨e,fun _ hi => (mem_filter.mp (h hi)).2.1⟩,
        fun _ hi => (mem_filter.mp (h hi)).2.2⟩
    rintro ⟨⟨e,h⟩,q⟩
    exact ⟨e,fun _ hi => mem_filter.mpr ⟨mem_univ _,h hi,q _ hi⟩⟩
  simp only [rate,law]
  by_cases e : v=w ∧ Disjoint A V <;> simp [segment,test,Masks.ind,e]

theorem emptyTest (a : ℕ) (A : WordMask) : D.test a a A = 1 := by
  have e (x : X) : D.quiet a a A x := fun _ _ h k => False.elim ((not_lt_of_ge h) k)
  simpa [test,Masks.ind,e] using D.norm
#print axioms window
#print axioms emptyTest
end Digits
end

section
section
namespace Digits
variable {X : Type} [Fintype X] (D : Digits X)
def splitBit (a : ℕ) (i : Fin 4) : ℚ :=
  if a ≤ i.val then 1/2^(i.val-a+1) else 0
theorem splitPos (a : ℕ) (i : Fin 4) : 0 ≤ splitBit a i := by
  unfold splitBit
  split <;> positivity

def centered (a : ℕ) : RankLaw ((Fin 4 × X) ⊕ (Unit × X)) :=
  merge (mix (splitBit a) (splitPos a) (fun i => D.segment a i.val {i} false))
    (mix (fun _ : Unit => 1/2^(4-a)) (fun _ => by positivity) (fun _ => D.segment a 4 ∅ true))

def gone (a : ℕ) (A : WordMask) :=
  ∑ i : Fin 4,splitBit a i * (if i∉A then D.test a i.val A else 0)

def kept (a : ℕ) (A : WordMask) := D.test a 4 A / 2^(4-a)

theorem centeredGone (a : ℕ) (A : WordMask) :
    (D.centered a).rate A false = D.gone a A := by
  simp [centered,mergeRate,mixRate,window,gone]
theorem centeredKept (a : ℕ) (A : WordMask) :
    (D.centered a).rate A true = D.kept a A := by
  simp [centered,mergeRate,mixRate,window,kept,div_eq_mul_inv,mul_comm]
#print axioms centeredGone
#print axioms centeredKept
end Digits
end

section
namespace Digits
variable {X : Type} [Fintype X] (D : Digits X)
def allowed (M : WordMask) (i : Fin 4) : Prop := ∀ j∈M, j.val+1 ≠ i.val
def entryBit (M : WordMask) (i : Fin 4) : ℚ := if allowed M i then 1/2 else 0
theorem entryPos (M : WordMask) (i : Fin 4) : 0 ≤ entryBit M i := by
  unfold entryBit
  split <;> norm_num

def arrived (M : WordMask) :=
  mix (entryBit M) (entryPos M) fun i =>
    merge (merge (D.segment i.val i.val {i} false)
      (D.segment i.val (i.val+1) ∅ false)) (D.centered (i.val+1))

def arrivalGone (M A : WordMask) :=
  ∑ i : Fin 4,entryBit M i * (Masks.ind (i∉A) + D.test i.val (i.val+1) A + D.gone (i.val+1) A)

def arrivalKept (M A : WordMask) :=
  ∑ i : Fin 4,entryBit M i * D.kept (i.val+1) A

theorem arrivalGoneEq (M A : WordMask) :
    (D.arrived M).rate A false = D.arrivalGone M A := by
  simp [arrived,mixRate,mergeRate,centeredGone,window,arrivalGone,emptyTest,Masks.ind]
  apply sum_congr rfl
  intro i _
  by_cases p : i∈A <;> simp [p]
theorem arrivalKeptEq (M A : WordMask) :
    (D.arrived M).rate A true = D.arrivalKept M A := by
  simp [arrived,mixRate,mergeRate,centeredKept,window,arrivalKept]
#print axioms arrivalGoneEq
#print axioms arrivalKeptEq
end Digits
end

namespace Digits
variable {X : Type} [Fintype X] (D : Digits X)

def packed (k n h : ℕ) (M : WordMask) :=
  (∑ r ∈ range (k+1),∑ s ∈ range (n+1),
    if r+s=h then difference (fun A =>
      ((k.choose r:ℚ)*D.gone 0 A^(k-r)*D.kept 0 A^r) *
      ((n.choose s:ℚ)*D.arrivalGone M A^(n-s)*D.arrivalKept M A^s)) M
    else 0) / n.factorial

theorem packedEq (k n h : ℕ) (M : WordMask) :
    D.packed k n h M = (D.centered 0).rankCoeff (D.arrived M) k n h M := by
  simp only [packed,rankCoeff,difference,pairPrice,counts,centeredGone,centeredKept,
    arrivalGoneEq,arrivalKeptEq]
theorem exactPacked (k n h : ℕ) (M : WordMask) :
    D.packed k n h M =
      (∑ b : Population _ _ k n,(D.centered 0).rankReceipt (D.arrived M) h M b)/n.factorial := by
  rw [packedEq,exactRank]
theorem packedPos (k n h : ℕ) (M : WordMask) : 0 ≤ D.packed k n h M := by
  rw [packedEq]
  apply nonnegative
#print axioms exactPacked
#print axioms packedPos
end Digits
end

section
namespace Digits
variable {X : Type} [Fintype X] (D : Digits X)

abbrev Old (X : Type) := (Fin 4 × X) ⊕ (Unit × X)
abbrev New (X : Type) := Fin 4 × ((X ⊕ X) ⊕ Old X)

def compiled (k n h : ℕ) (B M : WordMask) :=
  (∑ r ∈ range (k+1),∑ s ∈ range (n+1),
    if r+s=h then difference (fun A =>
      ((k.choose r:ℚ)*D.gone 0 A^(k-r)*D.kept 0 A^r) *
      ((n.choose s:ℚ)*D.arrivalGone B A^(n-s)*D.arrivalKept B A^s)) M
    else 0) / n.factorial

theorem compileEq (k n h : ℕ) (B M : WordMask) :
    D.compiled k n h B M = (D.centered 0).rankCoeff (D.arrived B) k n h M := by
  simp only [compiled,rankCoeff,difference,pairPrice,counts,centeredGone,centeredKept,
    arrivalGoneEq,arrivalKeptEq]

def clear {n : ℕ} (M : WordMask) (y : Fin n → New X) : Prop := ∀ i,allowed M (y i).1

theorem restricted {n : ℕ} (y : Fin n → New X) (M : WordMask) :
    (D.arrived M).laneMass y =
      if clear M y then (D.arrived ∅).laneMass y else 0 := by
  unfold laneMass
  split
  · rename_i e
    apply prod_congr rfl
    intro i _
    have p : allowed ∅ (y i).1 := by simp [allowed]
    simp only [arrived,mix,entryBit,p,e i,if_true]
  rename_i e
  unfold clear at e
  push Not at e
  obtain ⟨i,p⟩ := e
  exact prod_eq_zero (mem_univ i) (by simp [arrived,mix,entryBit,p])

theorem restrictedReceipt {k n : ℕ} (b : Population (Old X) (New X) k n) (M : WordMask) (h : ℕ) :
    (D.centered 0).rankReceipt (D.arrived M) h M b =
    if clear M b.2 then (D.centered 0).rankReceipt (D.arrived ∅) h M b else 0 := by
  unfold rankReceipt
  rw [restricted]
  split
  · rfl
  simp
#print axioms restrictedReceipt
end Digits
end

section
section
namespace Digits
variable {X : Type} [Fintype X] (D : Digits X)

def delta (k n h : ℕ) (M : WordMask) :=
  D.compiled k n h ∅ M - D.packed k n h M

theorem deltaEq (k n h : ℕ) (M : WordMask) :
    D.delta k n h M =
    (∑ b : Population (Old X) (New X) k n,
      if clear M b.2 then 0 else (D.centered 0).rankReceipt (D.arrived ∅) h M b)/n.factorial := by
  rw [delta,compileEq,packedEq,exactRank,exactRank,←sub_div,←sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro b _
  rw [restrictedReceipt]
  split <;> simp

theorem deltaPos (k n h : ℕ) (M : WordMask) : 0 ≤ D.delta k n h M := by
  rw [deltaEq]
  apply div_nonneg _ (by positivity)
  apply sum_nonneg
  intro b _
  split
  · exact le_rfl
  exact mul_nonneg (mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => (D.centered 0).ok _)
    (prod_nonneg fun _ _ => (D.arrived ∅).ok _)) (indPos _)) (indPos _)

theorem totalEq (k n h : ℕ) (M : WordMask) :
    D.delta k n h M + D.packed k n h M = D.compiled k n h ∅ M :=
  sub_add_cancel _ _
#print axioms deltaEq
#print axioms deltaPos
#print axioms totalEq
end Digits
end

section
namespace Digits
variable {X U : Type} [Fintype X] [Fintype U]
    (D : Digits X) (u : U → ℚ) (T : U → Digits X)
abbrev Outcomes (X : Type) (k n : ℕ) := Population (Old X) (New X) k n

def mode (k n h : ℕ) (M : WordMask) (clean : Bool) :=
  if clean then D.packed k n h M else D.delta k n h M

def share {k n : ℕ} (h : ℕ) (M : WordMask) (clean : Bool) (b : Outcomes X k n) :=
  if clean=true ↔ clear M b.2 then
    (D.centered 0).rankReceipt (D.arrived ∅) h M b else 0

theorem modeEq (k n h : ℕ) (M : WordMask) (clean : Bool) :
    D.mode k n h M clean =
    (∑ b : Outcomes X k n,D.share h M clean b)/n.factorial := by
  cases clean
  · rw [mode,if_neg (by decide),deltaEq]
    apply congrArg (· / (n.factorial:ℚ))
    apply sum_congr rfl
    intro b _
    by_cases e : clear M b.2 <;> simp [share,e]
  rw [mode,if_pos rfl,exactPacked]
  apply congrArg (· / (n.factorial:ℚ))
  apply sum_congr rfl
  intro b _
  rw [restrictedReceipt]
  simp [share]

def meanMode (k n h : ℕ) (M : WordMask) (clean : Bool) :=
    ∑ i,u i*(T i).mode k n h M clean

theorem meanEq (k n h : ℕ) (M : WordMask) (clean : Bool) :
    meanMode u T k n h M clean =
    (∑ i,∑ b : Outcomes X k n,u i*(T i).share h M clean b)/n.factorial := by
  simp only [meanMode,modeEq,←mul_div_assoc,mul_sum,sum_div]
#print axioms modeEq
#print axioms meanEq
end Digits
end

namespace Digits
open Rolling
variable {X U : Type} [Fintype X] [Fintype U]
    (u : U → ℚ) (T : U → Digits X) (w : Rolling.Block) (p z : Census)
    (M : WordMask) (clean endBlock : Bool) (j r s : ℕ)

def remainder :=
  (1/3:ℚ)^s * w.marker * (1/(if endBlock then 256 else 512))^(j+(r+s)-w.returns)

theorem rankEdge
    (legal : Rolling.admissible w p j (r+s) ∧ Rolling.changed endBlock w p j (r+s)=z)
    (valid : w.valid)
    (price : meanMode u T w.k w.fresh w.survivors M clean ≤ w.rank)
    (f : U → Outcomes X w.k w.fresh → ℚ)
    (localPrice : ∀ i b, f i b ≤
      u i*(T i).share w.survivors M clean b * remainder w endBlock j r s) :
    (∑ i,∑ b,f i b) / w.fresh.factorial ≤ channel endBlock w p z j r s := by
  have nz : 0 ≤ remainder w endBlock j r s := by
    have x := valid.2.2.2.2
    unfold remainder
    split <;> positivity
  have e := mul_le_mul_of_nonneg_right price nz
  rw [meanEq,div_mul_eq_mul_div,sum_mul] at e
  simp_rw [sum_mul] at e
  rw [channel,if_pos legal]
  calc
    _ ≤ _ := div_le_div_of_nonneg_right
      (sum_le_sum fun i _ => sum_le_sum fun b _ => localPrice i b) (by positivity)
    _ ≤ _ := e
    _ = _ := by unfold remainder; ring
#print axioms rankEdge
end Digits
end

namespace Digits

def face (a b : Fin 5) (i : Fin 4) (d : Bool) : Prop :=
  (a.val ≤ i.val → i.val < b.val → d=true) ∧ (i.val=b.val → d=false)
def pattern (a b : Fin 5) (x : Fin 4 → Bool) : Prop :=
  ∀ i,face a b i (x i)

theorem separateBits (a b : Fin 5) :
    (∑ x : Fin 4 → Bool,Masks.ind (pattern a b x)) =
    ∏ i : Fin 4,∑ d : Bool,Masks.ind (face a b i d) := by
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro x _
  by_cases e : pattern a b x
  · rw [prod_eq_one (fun i _ => show Masks.ind (face a b i (x i))=1 by simp [Masks.ind,e i])]
    simp [Masks.ind,e]
  rw [show Masks.ind (pattern a b x)=0 by simp [Masks.ind,e]]
  unfold pattern at e
  push Not at e
  obtain ⟨i,h⟩ := e
  exact (prod_eq_zero (mem_univ i) (by simp [Masks.ind,h])).symm

theorem bitChoices (a b : Fin 5) (i : Fin 4) (h : a ≤ b) :
    (∑ d : Bool,Masks.ind (face a b i d)) =
      if a.val ≤ i.val ∧ i.val ≤ b.val then 1 else 2 := by
  by_cases e : i.val = b.val
  · have _m : a.val ≤ i.val := by omega
    simp [Masks.ind,face,e,show a.val≤b.val from h]
  by_cases m : a.val ≤ i.val ∧ i.val < b.val
  · simp [Masks.ind,face,e,m.1,m.2,m.2.le]
  have n : ¬(a.val ≤ i.val ∧ i.val ≤ b.val) := by omega
  have d : a.val ≤ i.val → ¬i.val < b.val := fun v y => m ⟨v,y⟩
  rw [if_neg n]
  by_cases f : a.val ≤ i.val
  · simp [Masks.ind,face,e,d f] <;> norm_num
  simp [Masks.ind,face,e,f] <;> norm_num

theorem bitMass (a b : Fin 5) (h : a ≤ b) :
    (∑ x : Fin 4 → Bool,Masks.ind (pattern a b x))/16 =
       1/(2:ℚ)^(min (b.val+1) 4-a.val) := by
  rw [separateBits]
  simp_rw [fun i => bitChoices a b i h]
  have sizes : ∀ i j : Fin 5, i ≤ j →
    (∏ u : Fin 4, if i.val ≤ u.val ∧ u.val ≤ j.val then 1 else 2 : ℕ) *
    2^(min (j.val+1) 4-i.val)=16 := by decide +kernel
  have q := sizes a b h
  rw [div_eq_div_iff (by norm_num) (by positivity),one_mul]
  exact_mod_cast q
#print axioms bitMass
end Digits
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
