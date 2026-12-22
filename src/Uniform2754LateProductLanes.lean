import Uniform2754LateProductDigits

namespace Uniform2754.LateProduct.Digits

def rep (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | m+1 => 1 + b * rep b m

variable {b x y d n i : ℕ}

theorem rep_get (hb : 1 < b) (hi : i < n) : get b (rep b n) i = 1 := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    have h := split (x:=rep b (n+1)) (c:=rep b n) (by omega) (rep.eq_2 ..) hb
    cases i with
    | zero => rw [first,h.1]
    | succ i => rw [succ,h.2,ih (by omega)]

theorem rep_times (hb : 1 < b) (hi : i < n) (hx : x < b) :
    get b (rep b n * x) i = x := by
  have fit (j : ℕ) (hj : j ≤ i) : get b (rep b n) j * x < b := by
    rw [rep_get hb (by omega),Nat.one_mul]
    exact hx
  rw [times (by omega) fit,rep_get hb hi,Nat.one_mul]

theorem digits_le (hx : x < b^n) (h : ∀ j < n, get b x j ≤ get b y j) : x ≤ y := by
  induction n generalizing x y with
  | zero => simp at hx;omega
  | succ n ih =>
    rw [Nat.pow_succ] at hx
    have hb : 0 < b := by
      by_contra h
      rw [show b = 0 by omega,Nat.mul_zero] at hx
      omega
    have hi := ih (x:=x/b) (y:=y/b) ((Nat.div_lt_iff_lt_mul hb).mpr hx)
      (fun j hj => by simpa only [succ] using h (j+1) (by omega))
    have hm := Nat.mul_le_mul_left b hi
    have lo := h 0 (by omega)
    rw [first,first] at lo
    have hx' := Nat.mod_add_div x b
    have hy' := Nat.mod_add_div y b
    omega

/-- A masked right shift drops the low bits of each field independently. -/
theorem shift {k : ℕ} (hk : k ≤ d) (hi : i < n) (hd : 0 < d) (x : ℕ) :
    get (2^d) ((x >>> k) &&& (rep (2^d) n * (2^(d-k)-1))) i =
    get (2^d) x i / 2^k := by
  have hb : 1 < 2^d := Nat.one_lt_two_pow (by omega)
  have low : 2^(d-k)-1 < 2^d := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le d k)
    omega
  rw [mask,rep_times hb hi low,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,
    get,get,Nat.div_div_eq_div_mul,Nat.mul_comm (2^k),←Nat.div_div_eq_div_mul]
  rw [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (Nat.sub_le d k)),
    ←Nat.mod_mul_right_div_self,←Nat.pow_add,Nat.add_sub_of_le hk]

def larger (d n x y : ℕ) :=
  let a := rep (2^(d+1)) n
  let delta := a * 2^d + x - y
  let bit := (delta >>> d) &&& a
  y + (delta &&& (bit * (2^d-1)))

theorem highBit (d n x : ℕ) (hi : i < n) :
    get (2^(d+1)) ((x >>> d) &&& rep (2^(d+1)) n) i =
      get (2^(d+1)) x i / 2^d := by
  simpa using shift (k:=d) (Nat.le_succ d) hi (by omega) x

theorem select (hx : x < 2^d) (hy : y < 2^d) :
    let r := 2^d + x - y
    y + (r &&& ((r/2^d)*(2^d-1))) = max x y := by
  dsimp only
  by_cases h : x < y
  · rw [Nat.div_eq_of_lt (show 2^d + x - y < 2^d by omega),Nat.zero_mul,Nat.and_zero]
    omega
  · have hp : 0 < 2^d := by omega
    have eq : 2^d+x-y = x-y+2^d*1 := by omega
    obtain ⟨m,q⟩ := split hp eq (by omega)
    rw [q,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod,m]
    omega

theorem larger_get (hi : i < n) (size : y < (2^(d+1))^n)
    (hx : ∀ j < n, get (2^(d+1)) x j < 2^d)
    (hy : ∀ j < n, get (2^(d+1)) y j < 2^d) :
    get (2^(d+1)) (larger d n x y) i =
      max (get (2^(d+1)) x i) (get (2^(d+1)) y i) := by
  let b := 2^(d+1)
  have eq : b = 2^d*2 := Nat.pow_succ ..
  have hb : 1 < b := Nat.one_lt_two_pow (by omega)
  have hh : 2^d < b := by omega
  let a := rep b n
  let r := a * 2^d + x - y
  let v := (r >>> d) &&& a
  let z := r &&& (v * (2^d-1))
  have sum (j : ℕ) (hj : j < n) : get b (a*2^d+x) j = 2^d + get b x j := by
    have room (k : ℕ) (hk : k ≤ j) : get b (a*2^d) k + get b x k < b := by
      rw [rep_times hb (by omega) hh]
      have bound : get b x k < 2^d := hx k (by omega)
      omega
    rw [add (by omega) room,rep_times hb hj hh]
  have fit (j : ℕ) (hj : j < n) : get b y j ≤ get b (a*2^d+x) j := by
    rw [sum j hj]
    exact Nat.le_trans (Nat.le_of_lt (hy j hj)) (Nat.le_add_right ..)
  have le := digits_le size fit
  have delta (j : ℕ) (hj : j < n) : get b r j = 2^d + get b x j - get b y j := by
    unfold r
    rw [sub (by omega : 0 < b) le (fun k hk => fit k (by omega)),sum j hj]
  have vb (j : ℕ) (hj : j < n) : get b v j = get b r j / 2^d := highBit d n r hj
  have room (j : ℕ) (hj : j < n) : get b v j * (2^d-1) < b := by
    rw [vb j hj]
    have h : get b r j < b := Nat.mod_lt _ (by omega)
    have u : get b r j / 2^d < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have := Nat.mul_le_mul_right (2^d-1) (show get b r j / 2^d ≤ 1 by omega)
    rw [Nat.one_mul] at this
    omega
  have out (j : ℕ) (hj : j < n) :
      get b y j + get b z j = max (get b x j) (get b y j) := by
    have h : get b z j = get b r j &&& get b (v * (2^d-1)) j := mask (d+1) ..
    rw [h,times (by omega : 0 < b) (fun k hk => room k (by omega)),vb j hj,delta j hj]
    exact select (hx j hj) (hy j hj)
  change get b (y+z) i = _
  rw [add (by omega : 0 < b) (fun k hk => by
    rw [out k (by omega)]
    exact Nat.lt_trans (max_lt (hx k (by omega)) (hy k (by omega))) hh)]
  exact out i hi

#print axioms larger_get
end Uniform2754.LateProduct.Digits
