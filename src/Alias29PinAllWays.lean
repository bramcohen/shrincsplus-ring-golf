import Alias29PinAllBank
import Alias29PinAllCoreEq
import Alias29PinAllScalar
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
section
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
open _root_.Alias29 _root_.Alias29.Radix
def slot4 (L : FastEnd.Book) (k j d i : ℕ) :=
  let t := L.read k j d
  t.2 / t.1^i % t.1
theorem unroll4 (z v i : ℕ) : unpack z v i = v/z^i%z := by
  induction i generalizing v with
  | zero => simp [unpack]
  | succ i ih =>
    rw [unpack,ih,Nat.div_div_eq_div_mul,pow_succ']
theorem same4 (k j d X : ℕ) (b : Fin 11) (hb : b=9 ∨ b=10) :
    FastEnd.evaluate k j 9 d X = (compressed4 k j b d X:ℤ) := by
  rw [←fastEq4]
  rcases hb with rfl|rfl
  · rfl
  have h : FastEnd.projectAll 9=FastEnd.projectAll 10 := by
    rw [FastEnd.projectAll,FastEnd.projectAll]
    rfl
  have c : _root_.Alias29.FastRows.cnt 9=_root_.Alias29.FastRows.cnt 10 := by
    rw [cntFast]
    have p : Paths.packed 9=Paths.packed 10 := by
      rw [Paths.packed,Paths.packed,show Paths.lookup 9=Paths.lookup 10 by rfl,show radix 9=radix 10 by rfl]
    funext x y z w
    simp only [Paths.cnt,Paths.chunk,p]
  change _ = FastEnd.evaluate k j 10 d X
  simp only [FastEnd.evaluate,FastEnd.fastMass,FastEnd.projChunk,h,
    FastEnd.fieldVal,FastEnd.fields,FastEnd.degree,c,show FastRows.cap 9=FastRows.cap 10 by rfl]
  rfl
theorem slotEq4 (L : FastEnd.Book) (ok : L.valid) (k j d i : ℕ)
    (b : Fin 11) (hb : b=9 ∨ b=10) :
    slot4 L k j d i=read4 k j b d i := by
  rw [slot4,FastEnd.Book.readEq _ _ _ _ ok,read4,unroll4]
  simp only [same4 k j d _ b hb,←Int.natCast_add_one,Int.toNat_natCast]
#print axioms slotEq4
end

variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
open _root_.Alias29 _root_.Alias29.CDF Polynomial
theorem shapeCoeff8 (n i : ℕ) (h : i≤n) :
    (shapePoly n).coeff i = FastEnd.layouts i := by
  rw [shapePoly,finsetSum_coeff,sum_eq_single_of_mem i (mem_range.mpr (by omega))]
  · by_cases e : i=0
    · subst i; simp [shapeTerm,FastEnd.layouts]
    simp only [shapeTerm,e,iff_self,if_true,if_false,coeff_monomial]
    rfl
  intro j _ he
  by_cases hj : j=0
  · subst j;simp [shapeTerm]
  simp [shapeTerm,hj,coeff_monomial,he]
theorem waysEq8 (n d i : ℕ) (h : i≤n) :
    FastEnd.ways d i = ((shapePoly n)^d).coeff i := by
  induction d generalizing i with
  | zero => simp [FastEnd.ways,coeff_one]
  | succ d ih =>
    rw [FastEnd.ways,accFast,acc_eq,pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply sum_congr rfl
    intro j hj
    have l := mem_range.mp hj
    rw [ih _ (by omega),shapeCoeff8 _ _ (by omega)]
theorem facEq8 (n : ℕ) : FastEnd.fac n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n h => rw [FastEnd.fac,h,Nat.factorial_succ]
theorem combEq8 (n i : ℕ) : FastEnd.comb n i = n.choose i := by
  simp only [FastEnd.comb,facEq8]
  split
  · next h => exact (Nat.choose_eq_factorial_div_factorial h).symm
  next h => exact (Nat.choose_eq_zero_of_lt (by omega)).symm
theorem diffEq8 (f : ℕ → ℤ) (d : ℕ) :
    (FastEnd.diff f d:ℚ) = delta8 (fun i => (f i:ℚ)) d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    rw [FastEnd.diff,delta8,ih]
    simp
theorem signedEq8 (n d : ℕ) :
    (FastEnd.signed n d:ℚ) = delta8 (fun i => (polyPrice n i:ℚ)) d := by
  rw [FastEnd.signed,diffEq8]
  simp only [Int.cast_natCast,waysEq8 n _ _ le_rfl,facEq8,polyPrice]
#print axioms signedEq8
theorem headEq8 (d n a b : ℕ) :
    (FastEnd.headVal d n a b:ℚ) = 1020^5*grade8 d (n,a,b) := by
  simp only [FastEnd.headVal,grade8]
  split
  next h =>
    have e : FastEnd.bill a b=invoice a b := rfl
    have u : (1020:ℚ)^5 = 1020^(4-(a+b))*1020^(1+a+b) := by
      rw [←pow_add,show 4-(a+b)+(1+a+b)=5 by omega]
    rw [Int.cast_mul,signedEq8,Int.cast_natCast,Nat.cast_mul,e,Nat.cast_pow,merged,u]
    push_cast
    field_simp
  simp
theorem tailEq8 (d i l : ℕ) :
    (FastEnd.tailVal d i l:ℚ) = 1020^5*terminalPrice8 d i l := by
  simp only [FastEnd.tailVal,totalFast,_root_.Alias29.Transform.total_eq,Int.cast_sum,
    Int.cast_mul,Int.cast_natCast,Nat.cast_mul,combEq8,headEq8,terminalPrice8,mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring
#print axioms tailEq8
def priceDen4 (n : ℕ) : ℚ := 32400^n * 2025
theorem denEq4 (i j : ℕ) (b : Fin 11) (h : b=9 ∨ b=10) :
    (den4 b.val i j:ℚ)=priceDen4 (i+j) := by
  rcases h with rfl|rfl <;> norm_num [den4,radix,priceDen4]
theorem secondEq4 (L : FastEnd.Book) (ok : L.valid) (z i l : ℕ) :
    (FastEnd.second L z i l:ℚ) = priceDen4 (i+l)*1020^5*backPrice4 z i l := by
  simp only [FastEnd.second,totalFast,_root_.Alias29.Transform.total_eq,Int.cast_sum,Int.cast_mul,
    Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,combEq8,tailEq8,backPrice4,sum4,total4,
    denEq4 _ _ 10 (.inr rfl),mul_sum,sum_div]
  apply sum_congr rfl
  intro j hj
  refine sum_congr rfl fun d _ => sum_congr rfl fun a _ => ?_
  have e : FastEnd.take L i j d a=read4 i j 10 d a := slotEq4 L ok _ _ _ _ 10 (.inr rfl)
  have t : i+l=(i+j)+(l-j) := by have := mem_range.mp hj;omega
  rw [e,priceDen4,priceDen4,t,pow_add]
  push_cast
  field_simp
  <;> ring
#print axioms secondEq4
def fullDen8 (k h : ℕ) : ℚ := priceDen4 (2*(k+h))*2025*1020^5
theorem fullEq8 (L : FastEnd.Book) (ok : L.valid) (k h : ℕ) :
    (FastEnd.full L k h:ℚ) = fullDen8 k h*table8 k h := by
  rw [←fullPriceEq4]
  simp only [FastEnd.full,totalFast,_root_.Alias29.Transform.total_eq,Int.cast_sum,Int.cast_mul,
    Int.cast_natCast,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,combEq8,secondEq4 L ok,fullPrice4,sum4,total4,
    denEq4 _ _ 9 (.inl rfl),mul_sum,sum_div]
  apply sum_congr rfl
  intro j hj
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro a ha
  have e : FastEnd.take L k j d a=read4 k j 9 d a := slotEq4 L ok _ _ _ _ 9 (.inl rfl)
  have t : 2*(k+h)=(k+j)+(a+(h-j))+(k+h-a) := by
    have := mem_range.mp hj;have := mem_range.mp ha;omega
  rw [e,fullDen8,t]
  simp only [priceDen4,pow_add]
  push_cast
  field_simp
  <;> ring
#print axioms fullEq8
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
