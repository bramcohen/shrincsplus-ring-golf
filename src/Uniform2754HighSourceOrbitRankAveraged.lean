import Uniform2754HighSourceOrbitRankWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
open Finset Contacts Batch
open scoped Classical
noncomputable section
namespace Digits
set_option maxHeartbeats 2200000
set_option maxRecDepth 16000
section
section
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
end

section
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
end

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
end

section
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
end

section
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
end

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
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return.PriorMask.Last.RankLaw
