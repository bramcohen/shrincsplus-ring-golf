import Uniform2754SmallWide
namespace Uniform2754.ChainRimPack
open Polynomial Finset
set_option maxHeartbeats 2200000
set_option maxRecDepth 13000

def cell (q m t : ℕ) := (q+1)*(m+(q+1)*t)

theorem unique (q m t m' t' : ℕ) (hm : m≤q) (hm' : m'≤q)
    (eq : m+(q+1)*t = m'+(q+1)*t') : m=m' ∧ t=t' := by
  have r := congrArg (fun n => n % (q+1)) eq
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (Nat.lt_succ_of_le hm),
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le hm')] at r
  subst m'
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel eq)⟩

theorem isolated (a : ℕ[X]) (q j m t m' t' : ℕ) (h : a.natDegree ≤ q)
    (hj : j≤q) (hm : m≤q) (hm' : m'≤q) :
    (a * X ^ cell q m' t').coeff (j+cell q m t) =
      if m'=m ∧ t'=t then a.coeff j else 0 := by
  split
  · rename_i e
    rw [e.1,e.2,coeff_mul_X_pow]
  rename_i e
  rw [coeff_mul_X_pow']
  split
  · rename_i le
    apply coeff_eq_zero_of_natDegree_lt
    have neq : m'+(q+1)*t' ≠ m+(q+1)*t := fun x => e (unique q m' t' m t hm' hm x)
    unfold cell at *
    rcases neq.lt_or_gt with lo|hi
    · have z := Nat.mul_le_mul_left (q+1) lo
      rw [Nat.mul_succ] at z
      omega
    have z := Nat.mul_le_mul_left (q+1) hi
    rw [Nat.mul_succ] at z
    omega
  rfl

noncomputable def packet (q : ℕ) (a b c : ℕ[X]) :=
  (c*X^((q+1)*(q+1))+(b*X^(q+1)+a))^q

theorem expand (q : ℕ) (a b c : ℕ[X]) :
    packet q a b c =
    ∑ t ∈ range (q+1), ∑ m ∈ range (q-t+1),
     ((a^(q-t-m)*b^m*c^t) * X^cell q m t) * C ((q.choose t)*((q-t).choose m)) := by
  unfold packet
  rw [add_pow]
  refine sum_congr rfl fun t _ => ?_
  rw [add_pow,mul_sum,sum_mul]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_pow,mul_pow,←pow_mul,←pow_mul,cell,Nat.mul_add (q+1) m ((q+1)*t),←Nat.mul_assoc (q+1) (q+1) t,pow_add,map_mul]
  rw [show C (q.choose t : ℕ) = ((q.choose t : ℕ) : ℕ[X]) from C_eq_natCast _,
    show C ((q-t).choose m : ℕ) = (((q-t).choose m : ℕ) : ℕ[X]) from C_eq_natCast _]
  ring

theorem price (q j k m t : ℕ) (a b c : ℕ[X]) (ha : a.natDegree ≤ 1)
    (hb : b.natDegree ≤ 1) (hc : c.natDegree ≤ 1) (h : k+m+t=q) (hj : j≤q) :
    (packet q a b c).coeff (j+cell q m t) =
      (a^k*b^m*c^t).coeff j * (q.choose t * (q-t).choose m) := by
  rw [expand,finsetSum_coeff]
  have eq (t' m' : ℕ) (ht : t'≤q) (hm : m'≤q-t') :
     ((a^(q-t'-m')*b^m'*c^t')*X^cell q m' t'*C (q.choose t' * (q-t').choose m')).coeff
       (j+cell q m t) =
       (if m'=m ∧ t'=t then (a^(q-t'-m')*b^m'*c^t').coeff j else 0) *
         (q.choose t' * (q-t').choose m') := by
    rw [coeff_mul_C]
    apply congrArg (· * _)
    apply isolated _ _ _ _ _ _ _ _ hj (by omega) (by omega)
    exact natDegree_mul_le.trans ((Nat.add_le_add
      (natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le_of_le _ ha)
        (natDegree_pow_le_of_le _ hb))) (natDegree_pow_le_of_le _ hc)).trans (by simp;omega))
  rw [sum_eq_single_of_mem t (mem_range.mpr (by omega)),finsetSum_coeff,
    sum_eq_single_of_mem m (mem_range.mpr (by omega)),eq _ _ (by omega) (by omega),
    if_pos ⟨rfl,rfl⟩,show q-t-m=k by omega]
  · intro i hi hn
    rw [eq _ _ (by omega) (by simp at hi;omega),if_neg (fun e => hn e.1),zero_mul]
  intro i hi hn
  rw [finsetSum_coeff]
  apply sum_eq_zero
  intro v hv
  simp only [mem_range] at hi hv
  rw [eq _ _ (by omega) (by omega),if_neg (fun e => hn e.2),zero_mul]

#print axioms price
end Uniform2754.ChainRimPack

namespace Uniform2754.ChainRimPack
open Polynomial Finset
set_option maxHeartbeats 700000
set_option maxRecDepth 13000

structure Linear where
  stay : ℕ
  follow : ℕ

structure Row where
  left : Linear
  mid : Linear
  right : Linear

noncomputable def Linear.poly (a : Linear) : ℕ[X] := C a.stay + C a.follow * X

theorem Linear.degree (a : Linear) : a.poly.natDegree ≤ 1 := by
  unfold poly
  exact (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))

def scale : ℕ := 2^560
def Linear.digits (a : Linear) := a.stay + a.follow*scale
def Row.number (r : Row) (q : ℕ) : ℕ :=
  let h := 560*(q+1)
  (r.left.digits + (r.mid.digits <<< h) + (r.right.digits <<< (h*(q+1)))) ^ q


theorem packShift (a b : ℕ) : a <<< (560*b) = a * scale^b := by
  rw [Nat.shiftLeft_eq,scale,pow_mul]

theorem Linear.digits_eq (x : Linear) : x.poly.eval scale = x.digits := by
  have e (n : ℕ) : x.poly.eval n = x.stay + x.follow*n := by
    simp only [Linear.poly,eval_add,eval_mul,eval_C,eval_X]
  exact e scale

theorem Row.number_eq (r : Row) (q : ℕ) :
    r.number q = (packet q r.left.poly r.mid.poly r.right.poly).eval scale := by
  simp only [packet,Row.number,eval_add,eval_pow,eval_mul,eval_X,Linear.digits_eq]
  rw [Nat.mul_assoc 560 (q+1) (q+1),packShift,packShift]
  apply congrArg (· ^ q)
  rw [Nat.add_comm, Nat.add_comm (r.left.digits)]

def Row.size (r : Row) := r.left.stay + r.left.follow + r.mid.stay + r.mid.follow +
   r.right.stay + r.right.follow

theorem Row.size_eq (r : Row) (q : ℕ) :
    r.size ^ q = (packet q r.left.poly r.mid.poly r.right.poly).eval 1 := by
  simp only [packet,Row.size,Linear.poly,eval_add,eval_pow,eval_mul,eval_X,eval_C,one_pow,mul_one]
  congr 1
  ac_rfl

theorem batch {A : Type} [Fintype A] (r : A → Row) (w : A → ℕ)
    {q j k m t : ℕ} (fit : ∀ i, (r i).size ≤ 620000)
    (pop : (∑ i,w i) ≤ 2025) (hq : q≤28) (h : k+m+t=q) (hj : j≤q) :
    Small.Packed.limb scale (∑ i,w i * (r i).number q) (j+cell q m t) =
      (∑ i,w i * (((r i).left.poly^k * (r i).mid.poly^m * (r i).right.poly^t).coeff j)) *
        (q.choose t * (q-t).choose m) := by
  let F := ∑ i,C (w i) * packet q (r i).left.poly (r i).mid.poly (r i).right.poly
  have bound : F.eval 1 < scale := by
    simp only [F,eval_finsetSum,eval_mul,eval_C,←Row.size_eq]
    apply lt_of_le_of_lt (sum_le_sum (g:=fun i => w i * 620000^28) ?_)
    · rw [←sum_mul]
      exact lt_of_le_of_lt (Nat.mul_le_mul_right _ pop) (by unfold scale;decide +kernel)
    exact fun i _ => Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (fit i) _).trans
      (Nat.pow_le_pow_right (by decide) hq))
  have z := Small.Packed.polynomial_limb F scale bound (j+cell q m t)
  simp only [F,eval_finsetSum,eval_mul,eval_C,←Row.number_eq,finsetSum_coeff,coeff_C_mul] at z
  rw [z,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [price q j k m t _ _ _ (Linear.degree _) (Linear.degree _) (Linear.degree _) h hj,mul_assoc (w i)]

#print axioms batch
end Uniform2754.ChainRimPack
