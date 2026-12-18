import Uniform2754ChainCompactFields
namespace Uniform2754.ChainCompact.Cell
open Finset _root_.Alias29.Radix _root_.Alias29.Integer _root_.Alias29.Convolve
open Short2755.Primary.RootGame.Alias29.Lanes
set_option maxHeartbeats 700000
set_option maxRecDepth 16000
set_option exponentiation.threshold 100000

def multiplier (n : Nat) := (2^(459*n)-1)/(2^459-1)
def rep (n : Nat) := (B^n-1)/(B-1)
def mask (n : Nat) := (2^21-1)*rep n
def liftPart (n x : Nat) := ((x % 2^(21*n)) * multiplier n) &&& mask n
def lift49 (u : Nat) :=
  liftPart 20 u + (liftPart 20 (u >>> 420) <<< 9600) +
  (liftPart 8 (u >>> 840) <<< 19200) +
  ((((u >>> 1008) % 2^21) * rep 18) <<< 23040)

theorem geom (n : ℕ) : rep n = encode B n (fun _ => 1) := by
  have e : (B-1)*encode B n (fun _ => 1) + 1 = B^n := by
    induction n with
    | zero => simp [encode]
    | succ n ih =>
      unfold encode at *
      rw [sum_range_succ,mul_add,one_mul,pow_succ',add_right_comm,ih]
      rw [←one_mul (B^n)] -- simplify the leading coefficient
      rw [one_mul,show B^n + (B-1)*B^n = (B-1+1)*B^n by ring]
      rw [Nat.sub_add_cancel (by decide)]
  unfold rep
  rw [←e,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by decide)]

structure Entry where
  spent : ℕ
  weight : ℕ
  raw : ℕ
  tag : ℕ
  u : ℕ

def coeff (e : Entry) (i : ℕ) := e.weight * fieldAt 160 e.raw (i+1)
def fixed (e : Entry) := e.weight * fieldAt 160 e.raw 0
def mass (e : Entry) := fixed e + summ (coeff e) 12
def ok (e : Entry) : Bool := decide (e.spent ≤ 6 ∧ mass e < 2^170 ∧ lift49 e.u = inflate e.u)
def rawValue (e : Entry) (i : ℕ) := value 20 e.u e.tag i
def charge (e : Entry) (i : ℕ) :=
  if i=0 then mass e * rawValue e 0
  else fixed e * rawValue e 0 +
      ∑ j : Fin 12, coeff e j * rawValue e (nextLane i j e.spent)
def decoded (e : Entry) := offset e.tag * 2^20 * rep 66 + slope e.tag * lift49 e.u
def word (e : Entry) :=
  let v := decoded e
  let mean := v%B
  let k := digits (fun i => coeff e (11-i)) 12
  mass e * mean + B*(fixed e * mean * rep 65 +
    lane (18-e.spent) k (Alias29.Integer.padded v))

theorem mass_eq (e : Entry) : mass e = fixed e + ∑ j : Fin 12, coeff e j := by
  rw [mass,summed,← Fin.sum_univ_eq_sum_range]

theorem charge_le (e : Entry) (i : ℕ) : charge e i ≤ mass e * 2^293 := by
  have h (j : ℕ) : rawValue e j ≤ 2^293 := (value_lt _ _ _ _ (by decide : 20 ≤ 24)).le
  unfold charge
  split
  · exact Nat.mul_le_mul_left _ (h _)
  · rw [mass_eq,add_mul,sum_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (h _))
      (sum_le_sum fun j _ => Nat.mul_le_mul_left _ (h _))

theorem fixed_read (x r : ℕ) (h : x < B) (hr : r < 65) :
    unpack B (x * rep 65) r = x := by
  rw [geom]
  have e : x * encode B 65 (fun _ => 1) = encode B 65 (fun _ => x) := by
    simp [encode,mul_sum]
  rw [e]
  exact extract B (by decide) 65 (fun _ => x) (fun _ _ => h) r hr

theorem guard_ok (e : Entry) (h : ok e = true) :
    e.spent ≤ 6 ∧ mass e < 2^170 ∧ lift49 e.u = inflate e.u := of_decide_eq_true h

theorem word_read (e : Entry) (h : ok e = true) (i : ℕ) (hi : i < 66) :
    unpack B (word e) i = charge e i := by
  obtain ⟨hs,hm,hv⟩ := guard_ok e h
  have hg : decoded e = response 20 e.u e.tag := by
    rw [decoded,hv,inflate_eq,geom]; rfl
  have hk (j : Fin 12) : coeff e j < 2^170 := by
    refine lt_of_le_of_lt ?_ hm
    rw [mass_eq]
    exact (single_le_sum (f:=fun z : Fin 12 => coeff e z) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans (Nat.le_add_left _ _)
  have small (j : ℕ) : charge e j < B :=
    (charge_le e j).trans_lt ((Nat.mul_le_mul_right _ hm.le).trans_lt (by decide))
  have low : mass e * rawValue e 0 < B := by simpa [charge] using small 0
  have base : response 20 e.u e.tag % B = rawValue e 0 :=
    response_read 20 e.u e.tag 0 (by decide) (by decide)
  unfold word
  simp only [hg,base,reverseRow]
  cases i with
  | zero => rw [unpack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low]; simp [charge]
  | succ r =>
    rw [unpack,Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt low,zero_add]
    have hf : fixed e * rawValue e 0 < B :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) low
    have core (s : ℕ) (h : s < 65) :
        unpack B (fixed e * rawValue e 0 * rep 65) s +
        unpack B (lane (18-e.spent) (reversed B (fun j : Fin 12 => coeff e j))
          (Alias29.Integer.padded (response 20 e.u e.tag))) s = charge e (s+1) := by
      rw [fixed_read _ _ hf h,compact_dot (fun j : Fin 12 => coeff e j) 20 e.u e.tag e.spent s (by decide) hs h hk]
      simp only [dot,charge,Nat.succ_ne_zero,if_false]
      refine congrArg (fixed e * rawValue e 0 + ·) ?_
      apply sum_congr rfl
      intro j _
      rw [response_read 20 e.u e.tag (nextLane (s+1) j e.spent) (by decide) (by unfold nextLane; omega)]
      rfl
    rw [addAt _ _ _ _ (fun s h => (core s (by omega)).trans_lt (small _))]
    exact core _ (by omega)

def batch : List Entry → ℕ
  | [] => 0
  | e :: es => word e + batch es

def total : List Entry → ℕ → ℕ
  | [], _ => 0
  | e :: es, i => charge e i + total es i

theorem total_le (es : List Entry) (h : es.all ok = true) (i : ℕ) :
    total es i ≤ es.length * (2^170 * 2^293) := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have hm := (guard_ok e h.1).2.1
    rw [total,List.length_cons,Nat.succ_mul,add_comm]
    exact Nat.add_le_add (ih h.2) ((charge_le e i).trans (Nat.mul_le_mul_right _ hm.le))

theorem batch_read (es : List Entry) (h : es.all ok = true) (hl : es.length ≤ 65536)
    (i : ℕ) (hi : i < 66) : unpack B (batch es) i = total es i := by
  induction es generalizing i with
  | nil => simp [batch,total,Alias29.Radix.field]
  | cons e es ih =>
    have hs (j : ℕ) : total (e::es) j < B :=
      (total_le _ h j).trans_lt ((Nat.mul_le_mul_right _ hl).trans_lt (by decide))
    simp only [List.all_cons,Bool.and_eq_true] at h
    rw [List.length_cons] at hl
    have val (j : ℕ) (hj : j < 66) :
        unpack B (word e) j + unpack B (batch es) j = total (e::es) j := by
      rw [word_read _ h.1 _ hj,ih h.2 (by omega) _ hj,total]
    rw [batch,addAt _ _ _ _ (fun j hj => (val j (by omega)).trans_lt (hs _))]
    exact val i hi

def check (es : List Entry) (upper : ℕ → ℕ) : Bool :=
  es.all ok && decide (es.length ≤ 65536) &&
    (List.range 66).all (fun i => decide (fieldAt 480 (batch es) i ≤ upper i))

theorem verify (es : List Entry) (upper : ℕ → ℕ) (h : check es upper = true) :
    ∀ i < 66, total es i ≤ upper i := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  intro i hi
  have h' := of_decide_eq_true (List.all_eq_true.mp h.2 i (List.mem_range.mpr hi))
  rw [fieldAt_eq] at h'
  exact (batch_read es h.1.1 h.1.2 i hi).symm.trans_le h'
#print axioms verify
end Uniform2754.ChainCompact.Cell

