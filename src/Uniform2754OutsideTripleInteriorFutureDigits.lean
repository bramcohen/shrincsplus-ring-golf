import Uniform2754OutsideTripleInteriorFuturePacked
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.InteriorFuture
open Finset Contacts Batch
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 25000

def pathDigit (j v : ℕ) := v / pathRadix^j % pathRadix
def pathCount (j b p : ℕ) := pathDigit j (packedPaths b p)

private theorem splitSum (L : List Token) (f : Token → ℕ) (j : ℕ) :
    (L.map fun e => f e / pathRadix^j).sum =
      (L.map fun e => pathDigit j (f e)).sum +
      pathRadix * (L.map fun e => f e / pathRadix^(j+1)).sum := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.map_cons,List.sum_cons,ih,mul_add]
    have d := Nat.mod_add_div (f x / pathRadix^j) pathRadix
    rw [Nat.div_div_eq_div_mul,←pow_succ] at d
    unfold pathDigit
    omega

private theorem digBound (L : List Token) (f : Token → ℕ)
    (len : L.length ≤ 128) {j : ℕ} (hj : j<28)
    (h : ∀ e ∈ L, pathDigit j (f e) ≤ 128^j) :
    (L.map fun e => pathDigit j (f e)).sum ≤ 128^(j+1) ∧
    (L.map fun e => pathDigit j (f e)).sum < pathRadix := by
  have aux : (L.map fun e => pathDigit j (f e)).sum ≤ 128^j * L.length := by
    clear len
    induction L with
    | nil => simp
    | cons x L ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,mul_add,mul_one,add_comm]
      exact Nat.add_le_add (ih fun e m => h e (by simp [m])) (h x (by simp))
  have le := aux.trans (Nat.mul_le_mul_left (128^j) len)
  rw [←pow_succ] at le
  exact ⟨le,le.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 128) (show j+1 < 29 by omega))⟩

private theorem digitSum (L : List Token) (f : Token → ℕ)
    (len : L.length ≤ 128) (j : ℕ) (hj : j<28)
    (h : ∀ i ≤ j, ∀ e ∈ L, pathDigit i (f e) ≤ 128^i) :
    pathDigit j (L.map f).sum = (L.map fun e => pathDigit j (f e)).sum := by
  have carry (i : ℕ) (hi : i ≤ j) :
      (L.map f).sum / pathRadix^i = (L.map fun e => f e / pathRadix^i).sum := by
    induction i with
    | zero => simp
    | succ i ih =>
      have z := (digBound L f len (show i<28 by omega) (h i (by omega))).2
      rw [pow_succ,←Nat.div_div_eq_div_mul,ih (by omega),splitSum,
        Nat.add_mul_div_left _ _ (by decide : 0 < pathRadix),Nat.div_eq_of_lt z,zero_add,←pow_succ]
  unfold pathDigit
  rw [carry j le_rfl,splitSum,Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (digBound L f len hj (h j le_rfl)).2]
  rfl

theorem pathZero (b p : ℕ) :
    pathCount 0 b p = if 62 ≤ b then 1 else 0 := by
  unfold pathCount pathDigit packedPaths
  rw [pow_zero,Nat.div_one]
  split
  · decide
  exact Nat.mul_mod_right _ _

theorem pathDone {b : ℕ} (hb : 62 ≤ b) (p j : ℕ) : pathCount (j+1) b p = 0 := by
  have l : 1 < pathRadix^(j+1) := Nat.one_lt_pow (by omega) (by decide)
  unfold pathCount pathDigit packedPaths
  rw [if_pos hb,Nat.div_eq_of_lt l,Nat.zero_mod]

private theorem nextPack {b : ℕ} (hb : b < 62) (p : ℕ) :
    (childrenAt b p).length ≤ 128 ∧
    packedPaths b p = pathRadix * ((childrenAt b p).map
      (fun e => packedPaths (wholeJump e) (b+1))).sum := by
  have c := interiorPacked ⟨b,hb⟩
  simp only [packedOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at c
  refine ⟨(List.length_filter_le _ _).trans c.1,?_⟩
  rw [packedPaths,if_neg (by omega : ¬62 ≤ b)]
  congr 2
  apply List.map_congr_left
  intro e he
  apply c.2
  exact List.mem_eraseDups.mpr (List.mem_map.mpr ⟨e,(List.mem_filter.mp he).1,rfl⟩)

private theorem pathExact (j : ℕ) (hj : j ≤ 28) (b p : ℕ) :
    pathCount j b p ≤ 128^j ∧
      (∀ z, j=z+1 → b < 62 → pathCount j b p =
        ((childrenAt b p).map (fun e => pathCount z (wholeJump e) (b+1))).sum) := by
  induction j using Nat.strong_induction_on generalizing b p with
  | h j ih =>
    cases j with
    | zero => simp [pathZero];split <;> omega
    | succ j =>
      by_cases hb : 62 ≤ b
      · simp [pathDone hb,show ¬b<62 by omega]
      obtain ⟨len,eq⟩ := nextPack (by omega : b<62) p
      let f := fun e => packedPaths (wholeJump e) (b+1)
      have all : ∀ i ≤ j, ∀ e ∈ childrenAt b p, pathDigit i (f e) ≤ 128^i :=
        fun i _ _ _ => (ih i (by omega) (by omega) _ _).1
      have value : pathCount (j+1) b p =
          ((childrenAt b p).map (fun e => pathDigit j (f e))).sum := by
        rw [←digitSum _ _ len j (by omega) all]
        unfold pathCount pathDigit
        rw [eq,pow_succ',←Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (by decide)]
      rw [value]
      refine ⟨(digBound _ _ len (by omega : j<28) (all j le_rfl)).1,?_⟩
      rintro z h _
      cases h
      rfl

private theorem weighted (L : List Token) (g : Token → ℕ) (h : Token → Bool) :
    (((L.flatMap (fun e => List.replicate (mult e) e)).filter h).map g).sum =
      ((L.filter h).map (fun e => mult e * g e)).sum := by
  induction L with
  | nil => simp
  | cons e L ih =>
    cases eq : h e <;> simp [List.filter_append,List.sum_append,ih,eq,List.filter_replicate,List.sum_replicate_nat,List.map_replicate]

theorem pathStep {b j : ℕ} (hb : b < 62) (hj : j < 28) (p : ℕ) :
    (∑ e ∈ wholeCandidates b p,mult e * pathCount j (wholeJump e) (b+1)) ≤ pathCount (j+1) b p := by
  rw [(pathExact (j+1) hj b p).2 j rfl hb]
  unfold childrenAt relevantAt allTokens
  rw [List.filter_filter,weighted]
  have eq : wholeCandidates b p =
      (short.filter (fun e => decide (p=0 ∨ ¬WholeHits (p-1) e) && decide (WholeHits b e))).toFinset := by
    ext e
    simp [wholeMem,and_comm]
  rw [eq]
  exact sumList _ _

#print axioms pathStep
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.InteriorFuture
