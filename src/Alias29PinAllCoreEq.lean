import Alias29PinAllNumbers4
import Alias29Specialize
import Alias29PinAllCore
import Alias29ContactsPairProjectFast
import Alias29FastValue
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
section
section
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
variable (k j : ℕ) (b : Fin 11)
theorem dotEq4 (d : ℕ) (F : ℕ → ℚ) :
    total4 k j b d F =
      ∑ m ∈ univ.filter (fun m => degree4 m=d),∑ u ∈ range (k+1),∑ v ∈ range (j+1),
        moment8 k j u v b m * F (u+v) := by
  rw [readEq4]
  simp only [Fintype.sum_prod_type]
  rw [sum_comm,sum_div]
  conv_rhs => rw [sum_filter]
  apply sum_congr rfl
  intro m _
  by_cases e : degree4 m=d
  · simp only [coeff4,e,if_true,index4]
    rw [sum_comm,sum_div,← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro u _
    rw [sum_comm,sum_div,← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro v _
    rw [sampleEq4 _ _ _ _ _ _ (by omega) (by omega),←sum_mul,div_mul_eq_mul_div]
  simp [coeff4,e]
theorem maxDegree4 (m : Masks.Mask) : degree4 m < 5 := by
  have h : degree4 m ≤ Fintype.card (Fin 4) := card_le_univ _
  simp at h;omega
def sum4 (k j : ℕ) (b : Fin 11) (F : ℕ → ℕ → ℚ) :=
  ∑ d ∈ range 5,total4 k j b d (F d)
theorem sumEq4 (F : ℕ → ℕ → ℚ) :
    sum4 k j b F =
      ∑ m : Masks.Mask,∑ u ∈ range (k+1),∑ v ∈ range (j+1),
        moment8 k j u v b m * F (degree4 m) (u+v) := by
  have h : ∀ m ∈ univ,degree4 m ∈ range 5 := fun m _ => mem_range.mpr (maxDegree4 m)
  rw [sum4,←sum_fiberwise_of_maps_to h]
  apply sum_congr rfl
  intro d _
  rw [dotEq4]
  apply sum_congr rfl
  intro m hm
  rw [(mem_filter.mp hm).2]
#print axioms sumEq4

def backPrice4 (z i l : ℕ) :=
  ∑ j ∈ range (l+1),(l.choose j:ℚ)*sum4 i j 10
    (fun d a => terminalPrice8 (z+d) a (l-j))
theorem backPriceEq4 (z i l : ℕ) :
    backPrice4 z i l = ∑ n : Masks.Mask,back8 (z+degree4 n) i l n := by
  unfold backPrice4 back8
  rw [sum_comm (s:=univ)]
  simp only [sumEq4,mul_sum,mul_assoc]
def fullPrice4 (k h : ℕ) :=
  ∑ j ∈ range (h+1),(h.choose j:ℚ)*sum4 k j 9
    (fun d a => backPrice4 d a (h-j))
theorem fullPriceEq4 (h : ℕ) : fullPrice4 k h = table8 k h := by
  unfold table8 mix8
  conv_rhs =>
    arg 2;ext m
    rw [sum_comm]
    arg 2;ext j
    rw [sum_comm]
    arg 2;ext u
    rw [sum_comm]
  conv_rhs => rw [sum_comm]
  simp only [fullPrice4,sumEq4,backPriceEq4,mul_sum,mul_assoc]
#print axioms fullPriceEq4
end

variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
variable (k j : ℕ) (b : Fin 11)
open _root_.Alias29.CDF _root_.Alias29.Transform
theorem cntEq9 (b : ℕ) (m : Quad) (h : ∀ i, m i ≤ 9) :
    cnt b (m 0) (m 1) (m 2) (m 3) = countAt (Paths.packed b) m := by
  have x := h 0; have y := h 1
  simp only [cnt,countAt,Nat.mul_eq_zero,or_assoc]
  split
  · rfl
  · unfold chunk
    rw [subword _ _ _ (by omega)]
    have e : idx (fun i => m i-1) =
        (m 0-1+17*(m 1-1)) + 289*((m 2-1)+17*(m 3-1)) := by unfold idx; ring
    rw [e]
def tile4 (b x y z w : ℕ) (r : Run) :=
  slots8 r * specialized b 1 x y z w {r.atom 1 with copies := 1,stay := 0}
theorem tileEq4 (b : ℕ) (t : Quad) (h : ∀ i,t i≤9) (r : Run) :
    tile4 b (t 0) (t 1) (t 2) (t 3) r = raw4 b t r := by
  have e : tuple4 (t 0) (t 1) (t 2) (t 3)=t := by funext i;fin_cases i <;> rfl
  let a := r.atom 1
  let u := restrictTo b a t
  have hu : ∀ i,u i≤9 := by
    intro i
    unfold u restrictTo
    split
    · exact h i
    unfold cap;split_ifs <;> decide
  rw [tile4,specialized_eq,fastRow,raw4,oneCount]
  simp only [e,Choice.run,pow_zero,mul_one]
  change slots8 r * (if Paths.visits b a t then cnt b (u 0) (u 1) (u 2) (u 3) else 0) = _
  rw [cntEq9 _ _ hu]
  rfl
def pieces4 (b x y z w : ℕ) :=
  let f := tile4 b x y z w
  ((still4.map f).sum,f (.initial 4),(new4.map f).sum,(thru4.map f).sum)
theorem piecesEq4 (b : ℕ) (t : Quad) (h : ∀ i,t i≤9) :
    pieces4 b (t 0) (t 1) (t 2) (t 3) = block4 b t := by
  have e := funext (tileEq4 b t h)
  rw [pieces4,e]
  rfl
#print axioms piecesEq4
end

variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
open _root_.Alias29 _root_.Alias29.CDF
set_option maxHeartbeats 7000000
set_option maxRecDepth 19000
abbrev RowCount4 := ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
def formula4 (fn : RowCount4) (b x y z w : Nat) :=
  let n := Paths.cap b+1
  (8 * ((if n ≤ x then fn b n n n n else 0)) + (
    4 * ((if n ≤ y then fn b x n n n else 0)) + (
    2 * ((if n ≤ z then fn b x y n n else 0)) + (
    1 * ((if n ≤ w then fn b x y z n else 0)) + (
    0)))),
   1 * (fn b x y z w),
   8 * ((if n ≤ x then fn b n n n n else 0)) + (
    8 * ((if n ≤ y then fn b n n n n else 0)) + (
    8 * ((if n ≤ z then fn b n n n n else 0)) + (
    8 * ((if n ≤ w then fn b n n n n else 0)) + (
    8 * (fn b x n n n) + (
    8 * (fn b n y n n) + (
    8 * (fn b n n z n) + (
    8 * (fn b n n n w) + (
    4 * ((if n ≤ y then fn b n n n n else 0)) + (
    2 * ((if n ≤ z then fn b n y n n else 0)) + (
    1 * ((if n ≤ w then fn b n y z n else 0)) + (
    4 * ((if n ≤ z then fn b n n n n else 0)) + (
    2 * ((if n ≤ w then fn b n n z n else 0)) + (
    4 * ((if n ≤ w then fn b n n n n else 0)) + (
    0)))))))))))))),
   1 * (fn b n y z w) + (
    2 * (fn b n n z w) + (
    4 * (fn b n n n w) + (
    8 * (fn b n n n n) + (
    0)))))
def pieceModel4 (fn : RowCount4) (b x y z w : ℕ) :=
  let f := fun r : Run => slots8 r * abstractRow fn b 1 x y z w {r.atom 1 with copies := 1,stay := 0}
  ((still4.map f).sum,f (.initial 4),(new4.map f).sum,(thru4.map f).sum)
theorem formulaOk4 (fn : RowCount4) (b x y z w : ℕ) :
    formula4 fn b x y z w=pieceModel4 fn b x y z w := by
  simp only [pieceModel4,still4,thru4,new4,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,abstractRow,mul_one,one_pow]
  rfl
theorem fastPieces4 (b x y z w : ℕ) :
    FastEnd.fields b x y z w = pieces4 b x y z w := by
  rw [show FastEnd.fields=formula4 FastRows.cnt by rfl,cntFast,formulaOk4]
  rfl
theorem fastDegree4 (b : ℕ) (t : Quad) :
    degree4 (markSlot b t)=FastEnd.degree b (t 0) (t 1) (t 2) (t 3) := by
  rw [degree4,card_eq_sum_ones,sum_filter]
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,markSlot,decide_eq_true_eq]
  rfl
theorem projAll4 (b : ℕ) : FastEnd.projectAll b=projectAll b := by
  rw [FastEnd.projectAll,accFast]
  rfl
theorem fastMass4 : FastEnd.fastMass=fastMass := by
  funext b x y z w
  simp only [FastEnd.fastMass,fastMass,projChunk,FastEnd.projChunk,projAll4]
theorem fastEq4 (k j : ℕ) (b : Fin 11) (d X : ℕ) :
    FastEnd.evaluate k j b.val d X = (compressed4 k j b d X:ℤ) := by
  simp only [FastEnd.evaluate,totalFast,fastMass4,compressed4,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero]
  symm
  apply projectFast b.val (fun t m => if degree4 m=d then (eval4 k j b.val t X:ℤ) else 0)
    (FastEnd.fieldVal k j b.val d X)
  intro t h
  rw [fastDegree4,FastEnd.fieldVal,fastPieces4,piecesEq4 _ _ h]
  rfl
#print axioms fastEq4
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
