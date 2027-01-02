import Alias29PinAllMatrix
import Alias29PinAllScaled
import Alias29PinAllCdf
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial
open Contacts Cover PhysicalRanks Finset Paired
open scoped Classical
noncomputable section
set_option maxHeartbeats 1250000
set_option maxRecDepth 8200
section
section
section
variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
set_option maxHeartbeats 6000000
def C8 : ℚ →+* Series8 where
  toFun := entry8 0
  map_one' := rfl
  map_zero' := AddMonoidAlgebra.single_zero _
  map_add' := AddMonoidAlgebra.single_add _
  map_mul' a b := by
    rw [entry8,entry8,entry8,AddMonoidAlgebra.single_mul_single,zero_add]
def tagD8 := entry8 (0,1,0) 1
def tagM8 := entry8 (0,0,1) 1
def tagS8 := entry8 (1,0,0) 1
def carry8 (f : Run → ℚ) (t : Series8) := C8 (partA8 f) + C8 (partB8 f)*t
def incoming8 (f : Run → ℚ) (t : Series8) := C8 (partX8 f) + C8 (partY8 f)*t
def centralSeries8 (f g : Run → ℚ) := carry8 f (carry8 g (1+tagD8))
def fresh8 (f g : Run → ℚ) :=
  incoming8 f (carry8 g (1+tagD8)) + incoming8 g (1+tagD8) + tagM8 + tagS8
theorem linear8 (c : Bool) (p : ℚ) (f g : Run → ℚ) :
    matrix8 c p f g = if c then centralSeries8 f g else 1+C8 p*fresh8 f g := by
  have h (x : ℚ) : C8 x=entry8 0 x := rfl
  cases c <;>
    simp [matrix8,centralSeries8,fresh8,carry8,incoming8,h,tagD8,tagM8,tagS8,entry8,
      mul_add,add_mul,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_add,
      AddMonoidAlgebra.one_def] <;> ac_rfl
#print axioms linear8
end

variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
def split8 (i : Fin 4) : Fin 8 := ⟨i.val,by omega⟩
def upper8 (i : Fin 4) : Fin 8 := ⟨4+i.val,by omega⟩
def coord8 : Fin 4 ⊕ Fin 4 ≃ Fin 8 where
  toFun := Sum.elim split8 upper8
  invFun j := if h : j.val<4 then .inl ⟨j.val,h⟩ else .inr ⟨j.val-4,by omega⟩
  left_inv j := by
    cases j <;> simp [split8,upper8]
  right_inv j := by
    dsimp only
    split <;> apply Fin.ext <;> simp [split8,upper8] <;> omega
def degree4 (x : Masks.Mask) := (univ.filter fun i => x i=true).card
theorem card8 (B : Finset (Fin 8)) : B.card=degree4 (left8 B)+degree4 (right8 B) := by
  have h := coord8.sum_comp (fun i => if i ∈ B then (1:ℕ) else 0)
  rw [Fintype.sum_sum_type] at h
  simp only [coord8,split8,upper8,Equiv.coe_fn_mk,Sum.elim_inl,Sum.elim_inr] at h
  simp only [degree4,left8,right8,decide_eq_true_eq]
  simp only [card_eq_sum_ones,sum_filter]
  refine Eq.trans ?_ h.symm
  simp

def pairMask8 : Finset (Fin 8) ≃ Masks.Mask × Masks.Mask where
  toFun B := (left8 B,right8 B)
  invFun z := univ.filter fun i => Sum.elim z.1 z.2 (coord8.symm i)
  left_inv B := by
    ext j
    obtain ⟨i,rfl⟩ := coord8.surjective j
    rw [mem_filter,Equiv.symm_apply_apply]
    cases i <;> simp [coord8,split8,upper8,left8,right8]
  right_inv z := by
    apply Prod.ext
    · funext i
      change decide (coord8 (.inl i) ∈ _) = _
      simp
    funext i
    change decide (coord8 (.inr i) ∈ _) = _
    simp
#print axioms card8
def grade8 (d : ℕ) (j : Degree8) :=
  if j.2.1+j.2.2 ≤ 4 then delta8 (fun i => (polyPrice j.1 i:ℚ)) d * merged j.2.1 j.2.2 else 0
def reward8 (d : ℕ) : Series8 →+ ℚ :=
  (Finsupp.liftAddHom (fun j : Degree8 => AddMonoidHom.mulLeft (grade8 d j))).comp
    AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom
theorem totalEq8 (B : Finset (Fin 8)) :
    total8 B = reward8 (degree4 (left8 B)+degree4 (right8 B)) := by
  rw [←card8]
  rfl
def surface8 (c : Fin 3 → ℕ) (m n : Masks.Mask) :=
  avg fun a : Rank8 9 => avg fun b : Rank8 10 =>
    reward8 (degree4 m+degree4 n) (∏ i, matrix8 (rep8 i).live (density (rep8 i))
      (rate4 9 a m) (rate4 10 b n) ^ c i)
theorem surfaceEq8 (g : H → Status) :
    endQuote g = ∑ m : Masks.Mask,∑ n : Masks.Mask,surface8 (count8 g) m n := by
  rw [pairEq8,pairQuote8,←Fintype.sum_prod_type' (surface8 (count8 g)),←pairMask8.sum_comp]
  apply sum_congr rfl
  intro B _
  simp only [kernelEq8,totalEq8]
  rfl
#print axioms surfaceEq8
theorem rewardScale8 (d : ℕ) (q : ℚ) (y : Series8) :
    reward8 d (C8 q*y) = q*reward8 d y := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [mul_add,map_add,ha,hb,map_add,mul_add]
  | single j a =>
    have h (v : ℚ) : reward8 d (AddMonoidAlgebra.single j v)=grade8 d j*v := by
      change Finsupp.liftAddHom _ (Finsupp.single j v) = _
      rw [Finsupp.liftAddHom_apply_single]
      rfl
    change reward8 d (AddMonoidAlgebra.single 0 q * _) = _
    rw [AddMonoidAlgebra.single_mul_single,zero_add,h,h]
    ring
def choose8 (p : ℚ) (n i : ℕ) := p^i*n.choose i
theorem expand8 (p : ℚ) (z : Series8) (n : ℕ) :
    (1+C8 p*z)^n = ∑ i ∈ range (n+1),C8 (choose8 p n i)*z^i := by
  rw [add_comm,add_pow]
  apply sum_congr rfl
  intro i _
  rw [one_pow,mul_one,mul_pow,choose8,map_mul,map_pow,map_natCast]
  ring
def basis8 (d k h : ℕ) (f g : Run → ℚ) :=
  reward8 d (centralSeries8 f g ^ k * fresh8 f g ^ h)
theorem basisEq8 (d : ℕ) (c : Fin 3 → ℕ) (f g : Run → ℚ) :
    reward8 d (∏ i,matrix8 (rep8 i).live (density (rep8 i)) f g ^ c i) =
    ∑ i ∈ range (c 1+1),∑ j ∈ range (c 2+1),
      (choose8 (1/2048) (c 1) i * choose8 (8/2048) (c 2) j) * basis8 d (c 0) (i+j) f g := by
  rw [Fin.prod_univ_three]
  simp only [linear8,rep8,Status.live,density,endUnits,if_true,Bool.false_eq_true,if_false]
  norm_num only [show ¬(4*8+0+1+11 ≤ (36:ℕ)) by decide,if_false,Nat.cast_ofNat,Nat.cast_one]
  rw [expand8,expand8,mul_sum,map_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,sum_mul,map_sum]
  apply sum_congr rfl
  intro j _
  rw [basis8,←rewardScale8,map_mul C8,pow_add]
  congr 1
  ring
#print axioms basisEq8
def component8 (k h : ℕ) (m n : Masks.Mask) :=
  avg fun a : Rank8 9 => avg fun b : Rank8 10 =>
    basis8 (degree4 m+degree4 n) k h (rate4 9 a m) (rate4 10 b n)
def extract8 (k h : ℕ) := ∑ m,∑ n,component8 k h m n
def reweight8 (c : Fin 3 → ℕ) (F : ℕ → ℕ → ℚ) :=
  ∑ i ∈ range (c 1+1),∑ j ∈ range (c 2+1),
    (choose8 (1/2048) (c 1) i * choose8 (8/2048) (c 2) j) * F (c 0) (i+j)
theorem componentEq8 (c : Fin 3 → ℕ) (m n : Masks.Mask) :
    surface8 c m n = reweight8 c (fun k h => component8 k h m n) := by
  simp only [surface8,basisEq8,sumAvg8,avgTimes,component8,reweight8]
theorem extraction8 (g : H → Status) :
    endQuote g = reweight8 (count8 g) extract8 := by
  rw [surfaceEq8]
  simp only [componentEq8,reweight8,extract8,mul_sum]
  conv_lhs =>
    arg 2;ext m
    rw [sum_comm]
    arg 2;ext i
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
#print axioms extraction8
def select8 (a b : ℚ) (n i : ℕ) := b^i*a^(n-i)*n.choose i
theorem binomial8 (a b : ℚ) (t : Series8) (n : ℕ) :
    (C8 a+C8 b*t)^n = ∑ i ∈ range (n+1), C8 (select8 a b n i)*t^i := by
  rw [add_comm,add_pow]
  apply sum_congr rfl
  intro i _
  rw [mul_pow,select8,map_mul,map_mul,map_pow,map_pow,map_natCast]
  ring
def second8 (d i l : ℕ) (g : Run → ℚ) :=
  reward8 d (carry8 g (1+tagD8)^i * (incoming8 g (1+tagD8)+tagM8+tagS8)^l)
theorem firstSplit8 (d k h : ℕ) (f g : Run → ℚ) :
    basis8 d k h f g =
      ∑ j ∈ range (h+1),∑ u ∈ range (k+1),∑ v ∈ range (j+1),
        ((h.choose j:ℚ)*select8 (partA8 f) (partB8 f) k u *
          select8 (partX8 f) (partY8 f) j v) * second8 d (u+v) (h-j) g := by
  let T := carry8 g (1+tagD8)
  let W := incoming8 g (1+tagD8)+tagM8+tagS8
  have e : fresh8 f g = incoming8 f T + W := by simp [fresh8,T,W,add_assoc]
  rw [basis8,e,add_pow,mul_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [centralSeries8,carry8,binomial8,sum_mul,map_sum]
  apply sum_congr rfl
  intro u _
  rw [incoming8,binomial8,sum_mul,sum_mul,mul_sum,map_sum]
  apply sum_congr rfl
  intro v _
  rw [second8,←rewardScale8,map_mul C8,map_mul C8,map_natCast C8,pow_add]
  congr 1
  unfold T W
  ring
#print axioms firstSplit8
theorem monomial8 (j : Degree8) (n : ℕ) :
    entry8 j 1 ^ n = entry8 (n • j) 1 := by
  induction n with
  | zero => rw [pow_zero,zero_smul]; rfl
  | succ n h =>
    rw [pow_succ,h,succ_nsmul,entry8,entry8,entry8,AddMonoidAlgebra.single_mul_single,mul_one]
theorem terminal8 (d i l : ℕ) :
    reward8 d ((1+tagD8)^i * (tagM8+tagS8)^l) =
      ∑ a ∈ range (i+1),∑ b ∈ range (l+1),
        (i.choose a:ℚ) * l.choose b * grade8 d (l-b,a,b) := by
  rw [add_comm 1,add_pow,add_pow,sum_mul,map_sum]
  apply sum_congr rfl
  intro a _
  rw [mul_sum,map_sum]
  apply sum_congr rfl
  intro b _
  have e (j : Degree8) : reward8 d (entry8 j 1)=grade8 d j := by
    change Finsupp.liftAddHom _ (Finsupp.single j 1) = _
    rw [Finsupp.liftAddHom_apply_single]
    exact mul_one _
  rw [one_pow,mul_one]
  rw [show tagD8 ^ a * (i.choose a:Series8) * (tagM8 ^ b * tagS8 ^ (l-b) * (l.choose b:Series8)) =
        C8 ((i.choose a:ℚ)*l.choose b)*(tagD8^a * (tagM8^b*tagS8^(l-b))) by
          rw [map_mul,map_natCast,map_natCast];ring,rewardScale8]
  congr 1
  rw [tagD8,tagM8,tagS8,monomial8,monomial8,monomial8,entry8,entry8,entry8,
    AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.single_mul_single,mul_one,mul_one]
  simp [Prod.mk_add_mk,Prod.smul_mk]
  exact e _
#print axioms terminal8
def terminalPrice8 (d i l : ℕ) :=
  ∑ a ∈ range (i+1),∑ b ∈ range (l+1),
    (i.choose a:ℚ) * l.choose b * grade8 d (l-b,a,b)
theorem secondSplit8 (d i l : ℕ) (g : Run → ℚ) :
    second8 d i l g =
      ∑ j ∈ range (l+1),∑ u ∈ range (i+1),∑ v ∈ range (j+1),
        ((l.choose j:ℚ)*select8 (partA8 g) (partB8 g) i u *
          select8 (partX8 g) (partY8 g) j v) * terminalPrice8 d (u+v) (l-j) := by
  rw [second8,add_assoc,add_pow,mul_sum,map_sum]
  apply sum_congr rfl
  intro j _
  rw [carry8,binomial8,sum_mul,map_sum]
  apply sum_congr rfl
  intro u _
  rw [incoming8,binomial8,sum_mul,sum_mul,mul_sum,map_sum]
  apply sum_congr rfl
  intro v _
  rw [terminalPrice8,←terminal8,←rewardScale8,map_mul C8,map_mul C8,map_natCast C8,pow_add]
  congr 1
  ring
#print axioms secondSplit8
end

variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
theorem scaleMean8 {A : Type} [Fintype A] (w y : ℚ) (a b : A → ℚ) :
    avg (fun i => w*a i*b i*y)=w*avg (fun i => a i*b i)*y := by
  simp_rw [mul_assoc w (a _) (b _)]
  rw [avgRight,avgTimes]
def moment8 (k j u v : ℕ) (b : Fin 11) (m : Masks.Mask) :=
  avg fun a : Rank8 b =>
    let f := rate4 b.val a m
    select8 (partA8 f) (partB8 f) k u * select8 (partX8 f) (partY8 f) j v
def back8 (d i l : ℕ) (n : Masks.Mask) :=
  ∑ j ∈ range (l+1),∑ u ∈ range (i+1),∑ v ∈ range (j+1),
    ((l.choose j:ℚ)*moment8 i j u v 10 n) * terminalPrice8 d (u+v) (l-j)
theorem backEq8 (d i l : ℕ) (n : Masks.Mask) :
    avg (fun b : Rank8 10 => second8 d i l (rate4 10 b n)) = back8 d i l n := by
  simp only [secondSplit8,sumAvg8,back8]
  refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  unfold moment8
  apply scaleMean8
def mix8 (k h : ℕ) (m n : Masks.Mask) :=
  ∑ j ∈ range (h+1),∑ u ∈ range (k+1),∑ v ∈ range (j+1),
    ((h.choose j:ℚ)*moment8 k j u v 9 m) * back8 (degree4 m+degree4 n) (u+v) (h-j) n
theorem mixEq8 (k h : ℕ) (m n : Masks.Mask) :
    component8 k h m n = mix8 k h m n := by
  simp only [component8,firstSplit8,sumAvg8,mix8]
  refine sum_congr rfl fun j _ => sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [avgTimes,backEq8]
  unfold moment8
  apply scaleMean8
#print axioms mixEq8

end

variable {H : Type} [Fintype H] [DecidableEq H] {w : Path} {g : H → Status} {R : Ranks H}
open Paths
def table8 (k h : ℕ) := ∑ m,∑ n,mix8 k h m n
theorem tableEq8 (g : H → Status) :
    endQuote g = reweight8 (count8 g) table8 := by
  rw [extraction8]
  simp only [reweight8,extract8,mixEq8,table8]
theorem countSum8 (g : H → Status) :
    count8 g 0 + count8 g 1 + count8 g 2 = Fintype.card H := by
  have h := sum_fiberwise_of_maps_to
    (show ∀ j ∈ univ,group8 (g j) ∈ univ from fun _ _ => mem_univ _) (fun _ => (1:ℕ))
  simpa [count8,Fin.sum_univ_three] using h
theorem applyTable8 (g : H → Status) (T : ℕ → ℕ → ℚ)
    (cap : ∀ k h,k+h ≤ Fintype.card H → table8 k h ≤ T k h) :
    endQuote g ≤ reweight8 (count8 g) T := by
  rw [tableEq8,reweight8,reweight8]
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_left
  · apply cap
    have := countSum8 g
    simp only [mem_range] at hi hj
    omega
  unfold choose8
  positivity
#print axioms applyTable8

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial
