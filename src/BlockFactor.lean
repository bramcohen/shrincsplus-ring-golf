import WordLane
namespace Short2755.Primary.Trio.Track.Block
open ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset RootIndividual
open Grid.Join.CoverageSplit Grid.Join.CoverageSplit.Ledger Grid.Join.CoverageSplit.Ledger.Terminal
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice Rank
open _root_.Short2755.Primary.Trio.Joint (offset nextOffset endOffset)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5000000
attribute [local irreducible] edge lowPos other Rank.endpoint pos Rank.digit grant requirement vectorMax

variable (x : Phys) (v : Path)
def seenAt (n : ℕ) := n<43 ∧ touch (edge v n) (edge (liftPath x) n)
def memory : ℕ → Option ℕ
  | 0 => none
  | n+1 => if seenAt x v n then some n else memory n

def edgePrice (n : ℕ) :=
  if seenAt x v n then localCost v (liftPath x) (memory x v n) n * boost v (liftPath x) n else 1

theorem windowProd (m k : ℕ) :
    roll v (liftPath x) 43 (memory x v m) m k =
      ∏ j ∈ range k, edgePrice x v (m+j) := by
  induction k generalizing m with
  | zero => simp [roll]
  | succ k ih =>
    rw [prod_range_succ',roll]
    have z := ih (m+1)
    have id (j : ℕ) : m+1+j=m+(j+1) := by omega
    simp_rw [id] at z
    rw [←z,memory,Nat.add_zero,edgePrice]
    unfold seenAt
    by_cases e : m<43 ∧ touch (edge v m) (edge (liftPath x) m) <;> simp [e] <;> ring

def chunk (t : ℕ) := ∏ j ∈ range (width 16 t), edgePrice x v (offset t+j)
theorem splitAt (s : ℕ) :
    (∏ t ∈ range s, chunk x v t) = ∏ j ∈ range (offset s), edgePrice x v j := by
  induction s with
  | zero => simp [offset]
  | succ s ih =>
    rw [prod_range_succ,ih,nextOffset,prod_range_add]
    rfl

variable (seven : Bool)
def finalFactor : ℚ := if exactEnd x v then 1/2 else if echo x v=none then 1 else
  aliases seven * aliasUnit seven (restAge x v)/1024

def chunkPrice (t : ℕ) := chunk x v t * if t=13 then finalFactor x v seven else 1
theorem splitPrice :
    priceOne x v seven = startMass x v * ∏ t : Fin 14, chunkPrice x v seven t.val := by
  have h := windowProd x v 0 44
  simp only [memory,zero_add] at h
  rw [Fin.prod_univ_eq_prod_range,priceOne,rolled,h,←endOffset,←splitAt]
  unfold chunkPrice
  rw [prod_mul_distrib,prod_ite_eq',if_pos (show 13∈range 14 by decide),mul_assoc]
  rfl

theorem chunkNN (t : ℕ) : 0 ≤ chunkPrice x v seven t := by
  have g (s : ℕ) (o : Option ℕ) : 0 ≤ gapPrice s o := by
    have p := (oldAge s).1
    cases o with
    | none => rw [gapPrice]; positivity
    | some n =>
      rw [gapPrice,ordinaryPrice]
      split_ifs <;> positivity
  apply mul_nonneg
  · apply prod_nonneg
    intro j _
    rw [edgePrice]
    split
    · apply mul_nonneg _ (zero_le_one.trans (boostNN _ _ _))
      rw [localCost]
      split
      · norm_num
      · exact g _ _
    · exact zero_le_one
  · unfold finalFactor aliasUnit aliases recent
    split_ifs <;> norm_num

variable (i : Fin 31) (a : Item i x) (d : Shifts 14)

def pathStart := originSet x (paths i x a)

def localWeight (t : Fin 14) :=
  (∏ j, chunkPrice x (paths i x a j) seven t.val) *
    physicalFactor i x (paths i x a) t.val (d t).val

theorem localNN (t : Fin 14) : 0 ≤ localWeight x seven i a d t :=
  mul_nonneg (prod_nonneg (fun _ _ => chunkNN _ _ _ _)) (shiftNonnegative _ _ _ _ _)

theorem startProduct :
    (∏ j, startMass x (paths i x a j)) = binMass (load i) (pathStart x i a).card := by
  have u (j : Fin (load i)) : startMass x (paths i x a j) =
      if j ∈ pathStart x i a then 1/16 else 15/16 := by
    unfold pathStart originSet
    unfold startMass cutStart
    split_ifs with h k k
    · rfl
    · exact False.elim (k (mem_filter.mpr ⟨mem_univ _, by unfold starts;exact of_decide_eq_true h⟩))
    · exact False.elim (h (by rw [decide_eq_true_eq];exact (mem_filter.mp k).2))
    · rfl
  simp_rw [u]
  rw [prod_ite,show univ.filter (fun j => j ∉ pathStart x i a) = (pathStart x i a)ᶜ by ext;simp]
  simp [binMass,card_compl,div_pow]

theorem factored :
    actualWeight i x seven a d = binMass (load i) (pathStart x i a).card *
      ∏ t, localWeight x seven i a d t := by
  simp only [actualWeight,splitPrice,localWeight,productTerm,zero_add]
  rw [prod_mul_distrib,startProduct,prod_comm (s:=univ (α:=Fin (load i))),mul_assoc,prod_mul_distrib]
#print axioms factored
#print axioms localNN
end
end Short2755.Primary.Trio.Track.Block
