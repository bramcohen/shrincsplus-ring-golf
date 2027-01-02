import Uniform2754OrdinaryHistoryProbeCenterPhysical
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000
section
namespace Signed
variable {X B : Type} [Fintype X] [DecidableEq B]
variable (hit : X → Finset B) (d : X)

def avoid (q : X → ℚ) (U : Finset B) :=
  ∑ x,if ∀ b ∈ U,b ∉ hit x then q x else 0

theorem restrictSet (S R : Finset B) :
    (S \ R).powerset = S.powerset.filter (fun U => ∀ b ∈ U,b ∉ R) := by
  ext U
  simp only [mem_powerset,mem_filter,subset_iff,mem_sdiff]
  grind

theorem iid (q : X → ℚ) (n : ℕ) (S : Finset B) :
    eval hit (List.replicate n q) S =
      ∑ U ∈ S.powerset,(-1:ℚ)^U.card * avoid hit q U ^ n := by
  induction n generalizing S with
  | zero =>
    have g : (∏ _ ∈ S,(1+(-1:ℚ))) = ∑ U ∈ S.powerset,∏ _ ∈ U,(-1:ℚ) := prod_one_add S
    simp only [List.replicate_zero,eval,pow_zero,mul_one]
    simp only [prod_const] at g
    rw [←g]
    by_cases e : S=∅
    · simp [e]
    simp [e,card_ne_zero.mpr (nonempty_iff_ne_empty.mpr e)]
  | succ n ih =>
    rw [List.replicate_succ,eval]
    simp_rw [ih,restrictSet,sum_filter,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro U _
    rw [pow_succ]
    conv => rhs;arg 2;arg 2;unfold avoid
    rw [mul_sum,mul_sum]
    apply sum_congr rfl
    intro x _
    split <;> ring
#print axioms iid
end Signed
end

section
namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

variable {B X : Type} [Fintype X] [DecidableEq B] [DecidableEq X]
    (hit : X → Finset B) (d : X)
theorem adjustAvoid (dark : hit d=∅) (v : X → ℚ) (a : ℚ × ℚ) (U : Finset B) :
    Signed.avoid hit (Signed.adjust d v a) U =
      a.1 + a.2 * Signed.avoid hit v U := by
  let R := univ.filter (fun x => ∀ b ∈ U,b ∉ hit x)
  have h : d ∈ R := by simp [R,dark]
  simp only [Signed.avoid,←sum_filter]
  simp only [Signed.adjust,sum_add_distrib,←mul_sum]
  rw [sum_ite_eq']
  exact congrArg (fun m => m + a.2 * ∑ x ∈ R,v x) (if_pos h)

theorem powerDiff (dark : hit d=∅) (v : X → ℚ) (S : Finset B) (n : ℕ) :
    diff (fun i => Signed.eval hit (List.replicate i v) S) n =
    ∑ U ∈ S.powerset,(-1:ℚ)^U.card * (-2036+2048*Signed.avoid hit v U)^n := by
  have h := Signed.collect hit d dark v (List.replicate n (-2036,2048)) S
  rw [List.map_replicate,Signed.iid] at h
  simp only [adjustAvoid hit d dark] at h
  exact h.symm
#print axioms powerDiff
end Seam
end

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

namespace Center
section
section
local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N : Type} [Fintype N] [DecidableEq N]
  (r : Ranks J) (S : Finset Probe) (c : N → PhysicalRanks.Column) (j : N → J)
def silentWords (w : Path) (U : Finset Probe) (i : N) :=
  (univ : Finset Word).filter fun b => ∀ q ∈ U,q ∉ bright r S w b (c i) (j i)

theorem wordCount (w : Path) (U : Finset Probe) :
    (univ.filter fun b => ∀ q ∈ U,q ∉
      (univ.biUnion fun i => bright r S w (b i) (c i) (j i))) =
      Fintype.piFinset (silentWords r S c j w U) := by
  ext b
  simp only [mem_filter,mem_univ,true_and,mem_biUnion,Fintype.mem_piFinset,silentWords]
  grind

theorem centerSweep (w : Path) (fee : Finset Probe → ℚ) :
    (∑ b,∑ U ∈ (rest r S c j w b).powerset,fee U) =
      ∑ U ∈ S.powerset,(∏ i,((silentWords r S c j w U i).card:ℚ)) * fee U := by
  simp_rw [rest,Signed.restrictSet,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro U _
  rw [←sum_filter,wordCount,sum_const,nsmul_eq_mul,Fintype.card_piFinset,Nat.cast_prod]
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable {N T : Type} [Fintype N] [DecidableEq N] [Fintype T] [Fintype J] [DecidableEq J]
    (j0 : J) (v : J → ℚ) (S : Finset Probe)

def margin (w : Path) (r : Ranks J) (U : Finset Probe) :=
  -2036+2048*Signed.avoid (recorded w r S) (homogeneous j0 v w) U

theorem expand (w : Path) (r : Ranks J) (Q : Finset Probe) (k : ℕ) :
    diff (moment j0 v (recorded w r S) Q) k =
      ∑ U ∈ Q.powerset,(-1:ℚ)^U.card * margin j0 v S w r U ^ k := by
  have dark : recorded w r S (none,j0) = ∅ :=
    subset_empty.mp ((recordsIn w r S none j0).trans (scope (recordsFit w S)).dark.le)
  exact powerDiff (recorded w r S) (none,j0) dark (homogeneous j0 v w) Q k

def sweep (w : Path) (r : Ranks J) (c : N → PhysicalRanks.Column) (j : N → J) (k : ℕ) :=
  ∑ U ∈ S.powerset,(∏ i,((silentWords r S c j w U i).card:ℚ)) *
    ((-1:ℚ)^U.card * margin j0 v S w r U ^ k)

theorem reduceDiff (m : T → ℚ) (target : T → Path) (ranks : T → Ranks J)
    (c : T → N → PhysicalRanks.Column) (j : T → N → J)
    (C : ∀ t,N → Row p (target t)) (k : ℕ) :
    diff (fun i => ∑ t,∑ b,m t * total (C t) *
      moment j0 v (recorded (target t) (ranks t) S)
        (rest (ranks t) S (c t) (j t) (target t) b) i) k =
      ∑ t,m t * total (C t) * sweep j0 v S (target t) (ranks t) (c t) (j t) k := by
  have h := mixSum (T:=T × (N → Word)) (List.replicate k (-2036,2048))
    (fun z => m z.1 * total (C z.1))
    (fun z => moment j0 v (recorded (target z.1) (ranks z.1) S)
      (rest (ranks z.1) S (c z.1) (j z.1) (target z.1) z.2)) 0
  simp only [Fintype.sum_prod_type] at h
  refine h.symm.trans ?_
  apply sum_congr rfl
  intro t _
  rw [←mul_sum]
  congr 1
  change (∑ b,diff (moment j0 v (recorded (target t) (ranks t) S)
    (rest (ranks t) S (c t) (j t) (target t) b)) k) = _
  simp_rw [expand]
  exact centerSweep (ranks t) S (c t) (j t) (target t) _
end

local instance : DecidableEq Probe := Classical.typeDecidableEq Probe
variable {J X : Type} {w a b : Path} {p : X → Path}

variable [Fintype J] [DecidableEq J] (j0 : J) (v : J → ℚ) (S : Finset Probe)

def occupancy (w : Path) (r : Ranks J) (U : Finset Probe) (s : ↥(entire w)) :=
  ∑ a : Pattern s.val,∑ j,if ∀ q ∈ U,q ∉ recorded w r S (some ⟨s,a⟩,j) then 0
    else v j / (2^(8-s.val.1.val) * 1020)

theorem marginEq (tot : ∑ j,v j=1) (w : Path) (r : Ranks J) (U : Finset Probe) :
    margin j0 v S w r U = 12 - ∑ s,occupancy v S w r U s := by
  have one : ∑ x,homogeneous j0 v w x=1 :=
    (Signed.tagSum none j0 v tot _).trans (modelMass _ _)
  let p := homogeneous j0 v w
  let ok := fun x => ∀ q ∈ U,q ∉ recorded w r S x
  have eq : margin j0 v S w r U = 12 - ∑ x,if ok x then 0 else 2048*p x := by
    have h : Signed.avoid (recorded w r S) p U + ∑ x,(if ok x then 0 else p x) = 1 := by
      rw [Signed.avoid,←sum_add_distrib,←one]
      exact sum_congr rfl fun x _ => by dsimp only [ok,p];split <;> ring
    have e : (∑ x,if ok x then 0 else 2048*p x) = 2048 * ∑ x,if ok x then 0 else p x := by
      rw [mul_sum]
      exact sum_congr rfl fun x _ => by split <;> ring
    rw [e]
    change -2036 + 2048 * Signed.avoid (recorded w r S) p U = _
    linarith
  have dark (j : J) : recorded w r S (none,j) = ∅ :=
    subset_empty.mp ((recordsIn w r S none j).trans (scope (recordsFit w S)).dark.le)
  rw [eq,Fintype.sum_prod_type,Fintype.sum_option,Fintype.sum_sigma]
  have zero : (∑ j,if ok (none,j) then 0 else 2048*p (none,j)) = 0 := by
    simp [ok,dark]
  rw [zero,zero_add]
  congr 1
  apply sum_congr rfl
  intro s _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro j _
  dsimp only [ok]
  split
  · rfl
  simp [p,homogeneous,Signed.tag,Signed.conditional,model]
  ring
end Center
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
