import Uniform2754ChainScalarProofCone
import Uniform2754ChainScalarProofPhysical
namespace Uniform2754.ChainScalarProof
open Short2755.Primary.RootGame.Alias29.Reentry.Partial Finset
open _root_.Alias29
noncomputable section
open Short2755.Primary.RootGame.Alias29
open Contacts Paths Reentry Reentry.Paired
open scoped Classical
set_option maxHeartbeats 5000000
set_option maxRecDepth 22000
section
def asSub : M ≃ Sub where
  toFun m := univ.filter fun i => m i=true
  invFun S i := decide (i ∈ S)
  left_inv m := by funext i; simp
  right_inv S := by ext i; simp

theorem trans4 (A : Sub) (f : ℕ → ℚ) :
    (∑ B ∈ A.powerset, delta8 f B.card) = f A.card := by
  induction A using Finset.induction_on generalizing f with
  | empty => simp [delta8]
  | @insert i A h ih =>
    rw [sum_powerset_insert h,card_insert_of_notMem h,ih]
    have e : (∑ B ∈ A.powerset,delta8 f (insert i B).card) =
        ∑ B ∈ A.powerset,delta8 (fun n => f (n+1)-f n) B.card := by
      apply sum_congr rfl
      intro B hb
      rw [card_insert_of_notMem (fun hi => h (mem_powerset.mp hb hi)),delta8]
    rw [e,ih]
    ring

def resolution (f : M → ℕ) (z : ℕ → ℕ) :=
  ∀ g : ℕ → ℚ, (∑ m : M, (f m:ℚ)*delta8 g (degree4 m)) =
    ∑ d ∈ range 5, (z d:ℚ)*g d

theorem resolve {f} (a : Cone f) : ∃ z, resolution f z := by
  induction a with
  | atom S n =>
    refine ⟨fun d => if d=S.card then n else 0, ?_⟩
    intro g
    have h : S.card ∈ range 5 := mem_range.mpr (Nat.lt_succ_of_le
      (by simpa using (card_le_univ S)))
    rw [sum_eq_single_of_mem S.card h]
    · simp only [if_true]
      have z : (∑ m : M, (atomMass S n m:ℚ)*delta8 g (degree4 m)) =
          ∑ T : Sub, if T ⊆ S then (n:ℚ)*delta8 g T.card else 0 := by
        rw [←asSub.sum_comp]
        apply sum_congr rfl
        intro m _
        have e : asSub m ⊆ S ↔ cond S m := by simp [asSub,Finset.subset_iff,cond]
        by_cases q : cond S m
        · rw [if_pos (e.mpr q),atomMass,if_pos q]; rfl
        rw [if_neg (mt e.mp q),atomMass,if_neg q,Nat.cast_zero,zero_mul]
      rw [z,←sum_filter,show (univ.filter fun T : Sub => T ⊆ S) = S.powerset by ext; simp,←mul_sum,trans4]
    intro i _ hi
    simp [hi]
  | add _ _ ih jh =>
    obtain ⟨z,hz⟩ := ih
    obtain ⟨w,hw⟩ := jh
    refine ⟨fun i => z i+w i, ?_⟩
    intro g
    simp only [Nat.cast_add,add_mul,sum_add_distrib,hz g,hw g]
#print axioms resolve
end

section
def silentSet (b : ℕ) (x y : Fin (radix b)) (r : Run) : Sub :=
  univ.filter fun i => ¬vec b x i < (r.atSlot i.val).bid (vec b x i) (vec b y i)

theorem jointCount (b : ℕ) (x : Fin (radix b)) (r : Run) (hr : r.valid) (m : M) :
    oneCount b (.plain r) (testRank b x m) =
      ∑ y : Fin (radix b), atomMass (silentSet b x y r) 1 m := by
  apply Nat.cast_injective (R:=ℚ)
  rw [countValue _ _ _ (testBound b x m),Nat.cast_sum]
  apply sum_congr rfl
  intro y _
  have e : cond (silentSet b x y r) m ↔ clear4 b r x y m := by
    simp [cond,silentSet,clear4]
  change Masks.ind (_ ≤ _) = _
  rw [atomMass,e,clearIff4 _ _ hr]
  simp [Masks.ind,Choice.run]
  congr 1 <;> apply Subsingleton.elim

theorem rawCone (b : ℕ) (x : Fin (radix b)) (r : Run) (hr : r.valid) :
    Cone (fun m => raw4 b (testRank b x m) r) := by
  unfold raw4
  simp_rw [jointCount _ _ _ hr]
  exact (Cone.const _).mul (Cone.sum _ (fun y => atomMass (silentSet b x y r) 1)
    (fun y _ => Cone.atom ..))

theorem bucketCone (b : ℕ) (x : Fin (radix b)) (l : List Run)
    (h : ∀ r ∈ l,r.valid) :
    Cone (fun m => bucket4 b (testRank b x m) l) := by
  induction l with
  | nil => exact Cone.const 0
  | cons r l ih =>
    simp only [List.forall_mem_cons] at h
    exact (rawCone _ _ _ h.1).add (ih h.2)

theorem sampleCone (b : ℕ) (x : Fin (radix b)) (k j u v : ℕ) :
    Cone (fun m => sample4 b (testRank b x m) k j u v) := by
  have A := bucketCone b x still4 (by simp [still4, Run.valid])
  have B := rawCone b x (.initial 4) le_rfl
  have X := bucketCone b x new4 (by simp [new4, Run.valid])
  have Y := bucketCone b x thru4 (by simp [thru4, Run.valid])
  exact (((B.pow u).mul (A.pow (k-u))).mul (Cone.const (k.choose u))).mul
    (((Y.pow v).mul (X.pow (j-v))).mul (Cone.const (j.choose v)))
#print axioms sampleCone
end

section
theorem sameSigned (b : Fin 11) (hb : b=9 ∨ b=10) (k j : ℕ) (f : ℕ → ℕ → ℚ) :
    signedEval b k j f = signedEval 9 k j f := by
  have eq (d X : ℕ) : compressed4 k j b d X = compressed4 k j 9 d X :=
    Int.ofNat_inj.mp ((same4 k j d X b hb).symm.trans (same4 k j d X 9 (.inl rfl)))
  have aux (t : Fin 11) : signedEval t k j f = sum4 k j t (fun d i => delta8 (f i) d) :=
    (sumEq4 k j t (fun d i => delta8 (f i) d)).symm
  rw [aux,aux]
  simp only [sum4,total4,read4,eq,denEq4 k j b hb,denEq4 k j 9 (.inl rfl)]

def samples (k j u v : ℕ) (m : Masks.Mask) :=
  ∑ x : Rank8 9, sample4 9 (testRank 9 x m) k j u v

def massAt (k j i : ℕ) (m : Masks.Mask) :=
  ∑ u ∈ range (k+1), ∑ v ∈ range (j+1), if u+v=i then samples k j u v m else 0

theorem massAtSum (k j : ℕ) (m : Masks.Mask) (g : ℕ → ℚ) :
    (∑ i ∈ range (k+j+1), (massAt k j i m:ℚ) * g i) =
      ∑ u ∈ range (k+1), ∑ v ∈ range (j+1), (samples k j u v m:ℚ) * g (u+v) := by
  simp only [massAt,Nat.cast_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro u hu
  rw [sum_comm]
  apply sum_congr rfl
  intro v hv
  have := mem_range.mp hu
  have := mem_range.mp hv
  rw [sum_eq_single_of_mem (u+v) (mem_range.mpr (by omega)), if_pos rfl]
  intro i _ hi
  simp [Ne.symm hi]

theorem signedMass (k j : ℕ) (f : ℕ → ℕ → ℚ) :
    signedEval 9 k j f =
      (∑ i ∈ range (k+j+1), ∑ m : Masks.Mask, (massAt k j i m:ℚ) *
        delta8 (f i) (degree4 m)) / priceDen4 (k+j) := by
  unfold signedEval
  rw [sum_comm (s:=range (k+j+1)),sum_div]
  apply sum_congr rfl
  intro m _
  rw [massAtSum k j m (fun i => delta8 (f i) (degree4 m)),sum_div]
  apply sum_congr rfl
  intro u hu
  rw [sum_div]
  apply sum_congr rfl
  intro v hv
  rw [sampleEq4 _ _ _ _ _ _ (Nat.le_of_lt_succ (mem_range.mp hu))
    (Nat.le_of_lt_succ (mem_range.mp hv)),denEq4 _ _ 9 (.inl rfl),div_mul_eq_mul_div,samples,Nat.cast_sum]
  rfl
#print axioms signedMass
end

theorem coneAt (k j i : ℕ) : Cone (massAt k j i) := by
  unfold massAt
  refine Cone.sum _ (fun u m => ∑ v ∈ range (j+1), if u+v=i then samples k j u v m else 0) ?_
  intro u _
  refine Cone.sum _ (fun v m => if u+v=i then samples k j u v m else 0) ?_
  intro v _
  by_cases h : u+v=i
  · simp only [h,if_true]
    exact Cone.sum _ (fun x m => sample4 9 (testRank 9 x m) k j u v)
      (fun x _ => sampleCone ..)
  simp only [h,if_false]
  exact Cone.const 0

def census (k j i : ℕ) := Classical.choose (resolve (coneAt k j i))
theorem censusEq (k j i : ℕ) : resolution (massAt k j i) (census k j i) :=
  Classical.choose_spec (resolve (coneAt k j i))

def direct : Rows := fun k j i d => (census k j i d : ℚ) / priceDen4 (k+j)
theorem directGood : Good direct := by
  intro k j i d
  unfold direct priceDen4
  positivity

theorem directRealizes : Realizes direct := by
  intro b hb k j f
  rw [sameSigned b hb,signedMass,wordEval,sum_div]
  apply sum_congr rfl
  intro i _
  rw [censusEq k j i (f i),sum_div]
  apply sum_congr rfl
  intro d _
  rw [direct,div_mul_eq_mul_div]
#print axioms directRealizes
end
end Uniform2754.ChainScalarProof
