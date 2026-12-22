import Uniform2754LateProductLanes

namespace Uniform2754.LateProduct.Digits
set_option exponentiation.threshold 1024
set_option maxRecDepth 4096

abbrev base : ℕ := 2^768
abbrev unit : ℕ := 2^224
abbrev limit : ℕ := 2^420
abbrev room : ℕ := 2^248

structure Linear where
  a : ℕ
  e : ℕ
  l : ℕ

def Linear.fits (p : Linear) := p.a < room ∧ p.e < room ∧ p.l < room

def Linear.apply (p : Linear) (v e l : ℕ) := v*p.a + e*p.e + l*p.l

def fields (n x : ℕ) := x &&& (rep base n * (limit-1))

def selectMax (n x y : ℕ) := larger 767 n x (y % base^n)

def rounded (n x : ℕ) :=
  ((x + rep base n * (unit-1)) >>> 224) &&& (rep base n * (2^544-1))

structure Options where
  fresh : Linear
  x : Linear
  y : Linear
  z : Linear

def Options.fits (p : Options) :=
  p.fresh.fits ∧ p.x.fits ∧ p.y.fits ∧ p.z.fits

def next (p : Options) (m v : ℕ) :=
  let n := m*m
  let e := v >>> 768
  let l := v >>> (768*m)
  let a := selectMax n (p.fresh.apply v e l) (p.x.apply v e l)
  let b := selectMax n (p.y.apply v e l) (p.z.apply v e l)
  rounded n (selectMax n a b)


def Small (x : ℕ) := ∀ i, get base x i < limit

theorem read_shift (x j i : ℕ) :
    get base (x >>> (768*j)) i = get base x (i+j) := by
  rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul,get,get,Nat.div_div_eq_div_mul,
    Nat.add_comm i j,Nat.pow_add]

theorem small_shift {x : ℕ} (h : Small x) (j : ℕ) : Small (x >>> (768*j)) :=
  fun i => by rw [read_shift]; exact h _

theorem rep_size (n : ℕ) : rep base n * (base-1) + 1 = base^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rep,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,Nat.add_comm (base-1),
      Nat.add_assoc,Nat.sub_add_cancel (by decide : 1 ≤ base),Nat.pow_succ,
      ← ih,Nat.mul_comm base,Nat.add_mul,Nat.one_mul]

theorem fields_small (n x : ℕ) : Small (fields n x) := by
  intro i
  by_cases hi : i<n
  · rw [fields,mask,rep_times (by decide : 1 < base) hi (by decide : limit-1 < base),
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have h : fields n x ≤ rep base n * (limit-1) := Nat.and_le_right
  have lt := Nat.mul_le_mul_left (rep base n) (by decide : limit-1 ≤ base-1)
  have h' : fields n x < base^n := by
    rw [← rep_size]
    exact Nat.lt_succ_of_le (Nat.le_trans h lt)
  have le := Nat.pow_le_pow_right (by decide : 0 < base) (Nat.le_of_not_lt hi)
  rw [get,Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h' le),Nat.zero_mod]
  decide

theorem truncate (n x i : ℕ) (hi : i<n) : get base (x % base^n) i = get base x i := by
  induction i generalizing x n with
  | zero =>
    rw [first,first,Nat.mod_mod_of_dvd _ (show base ∣ base^n by simpa using Nat.pow_dvd_pow base (show 1 ≤ n by omega))]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [succ,Nat.pow_succ,Nat.mul_comm (base^n),Nat.mod_mul_right_div_self,succ,ih _ _ (by omega)]

theorem read_max {x y n i : ℕ} (hi : i<n)
    (hx : ∀ j < n, get base x j < 2^767)
    (hy : ∀ j < n, get base y j < 2^767) :
    get base (selectMax n x y) i = max (get base x i) (get base y i) := by
  have h : ∀ j < n, get base (y % base^n) j < 2^767 := fun j hj => by
    rw [truncate _ _ _ hj]; exact hy _ hj
  exact (larger_get (d:=767) hi (Nat.mod_lt y (Nat.pow_pos (by decide : 0 < base))) hx h).trans
    (congrArg (max (get base x i)) (truncate n y i hi))

theorem read_round {x n i : ℕ} (hi : i<n)
    (hx : ∀ j < n, get base x j < 2^767) :
    get base (rounded n x) i = (get base x i + (unit-1)) / unit := by
  have h (j : ℕ) (hj : j ≤ i) : get base x j + get base (rep base n * (unit-1)) j < base := by
    rw [rep_times (by decide) (by omega) (by decide)]
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right (hx j (by omega)) _) (by decide)
  exact (shift (d:=768) (k:=224) (by decide) hi (by decide) _).trans
    (congrArg (fun v => v/unit)
      ((add (by decide : 0 < base) h).trans
        (congrArg (get base x i + ·) (rep_times (by decide) hi (by decide)))))


theorem linear_bound {p : Linear} {v e l : ℕ} (hp : p.fits)
    (hv : v < limit) (he : e < limit) (hl : l < limit) :
    p.apply v e l < 2^767 := by
  have m (x y : ℕ) (hx : x < limit) (hy : y < room) :=
    Nat.mul_le_mul (Nat.le_of_lt hx) (Nat.le_of_lt hy)
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add (m v _ hv hp.1)
    (m e _ he hp.2.1)) (m l _ hl hp.2.2)) (by decide)

theorem read_linear {p : Linear} {v e l : ℕ} (hp : p.fits)
    (hv : Small v) (he : Small e) (hl : Small l) (i : ℕ) :
    get base (p.apply v e l) i =
      p.apply (get base v i) (get base e i) (get base l i) := by
  have unitBound {a x : ℕ} (ha : a < room) (hx : Small x) (j : ℕ) :
      get base (x*a) j = get base x j * a := by
    apply times (by decide)
    exact fun t _ => Nat.lt_of_le_of_lt
      (Nat.mul_le_mul (Nat.le_of_lt (hx t)) (Nat.le_of_lt ha)) (by decide)
  have h (j : ℕ) : get base v j * p.a + get base e j * p.e + get base l j * p.l < base :=
    Nat.lt_trans (linear_bound hp (hv j) (he j) (hl j)) (by decide)
  have left (j : ℕ) : get base (v*p.a+e*p.e) j = get base v j*p.a + get base e j*p.e := by
    rw [add (by decide : 0 < base),unitBound hp.1 hv,unitBound hp.2.1 he]
    intro t _
    rw [unitBound hp.1 hv,unitBound hp.2.1 he]
    exact Nat.lt_of_le_of_lt (Nat.le_add_right ..) (h t)
  unfold Linear.apply
  rw [add (by decide : 0 < base),left,unitBound hp.2.2 hl]
  intro t _
  rw [left,unitBound hp.2.2 hl]
  exact h t

def score (p : Options) (v e l : ℕ) :=
  max (max (p.fresh.apply v e l) (p.x.apply v e l))
    (max (p.y.apply v e l) (p.z.apply v e l))

theorem read_next {p : Options} {m v i : ℕ} (hp : p.fits)
    (hv : Small v) (hi : i < m*m) :
    get base (next p m v) i =
      (score p (get base v i) (get base v (i+1)) (get base v (i+m)) + (unit-1)) / unit := by
  let e := v >>> (768*1)
  let l := v >>> (768*m)
  have he : Small e := small_shift hv 1
  have hl : Small l := small_shift hv m
  let good := fun x => ∀ j < m*m, get base x j < 2^767
  have lin {q : Linear} (hq : q.fits) : good (q.apply v e l) := by
    intro j _
    rw [read_linear hq hv he hl]
    exact linear_bound hq (hv j) (he j) (hl j)
  have mx {x y : ℕ} (hx : good x) (hy : good y) : good (selectMax (m*m) x y) := by
    intro j hj
    rw [read_max hj hx hy]
    exact max_lt (hx j hj) (hy j hj)
  obtain ⟨hf,hx,hy,hz⟩ := hp
  have a := mx (lin hf) (lin hx)
  have b := mx (lin hy) (lin hz)
  unfold next
  dsimp only
  rw [read_round hi (mx a b),read_max hi a b,read_max hi (lin hf) (lin hx),
    read_max hi (lin hy) (lin hz),read_linear hf hv he hl,read_linear hx hv he hl,
    read_linear hy hv he hl,read_linear hz hv he hl]
  unfold e l
  rw [read_shift,read_shift]
  rfl

#print axioms read_next
#print axioms fields_small
end Uniform2754.LateProduct.Digits
