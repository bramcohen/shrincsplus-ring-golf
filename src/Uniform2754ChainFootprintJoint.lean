import Uniform2754ChainFootprintGatherGrid

/-! Share the geometric series and the threshold pass across masks. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather
open Finset _root_.Alias29
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 56000
set_option exponentiation.threshold 20000000
set_option Elab.async false

theorem liftedGather (u b d : ℕ) (v : Bool) (R T L : ℕ) (m a : PairLite.Mask)
    (h : Lifted u b R T L) :
    (mixGather u b d v R T L m a : ℤ) = gatherSum u b d v R T L m a := by
  rw [← mixGather_eq _ _ _ _ _ _ _ _ _ h,mixCast,←gatherSum_eq]
  exact congrArg (mixZ d) (funext fun _ => h _ _ _ _)

def eightZ (f : Bool → Bool → Bool → ℤ) :=
  f true true true + f true true false + (f true false true + f true false false) +
    (f false true true + f false true false + (f false false true + f false false false))

def payZ (y : Bool) (g : Bool → ℤ) :=
  if y then g false else 2*(g false+g true)

theorem payCast (y : Bool) (g : Bool → ℕ) :
    (pay y g : ℤ) = payZ y (fun v => g v) := by
  cases y <;> simp [pay,payZ]

theorem eightCast (f : Bool → Bool → Bool → ℕ) :
    (eight f : ℤ) = eightZ (fun a c r => f a c r) := by
  simp only [eight,eightZ,Nat.cast_add]

theorem wrap_add (q : List Quad) (F G : Grid) :
    wrap F q + wrap G q = wrap (fun x y z w => F x y z w + G x y z w) q := by
  induction q with
  | nil => rfl
  | cons p q ih =>
    obtain ⟨c,x,y,z,w⟩ := p
    rw [wrap,wrap,wrap,← ih,mul_add]
    ac_rfl

theorem wrap_pay (q : List Quad) (used : Bool) (F : Bool → Grid) :
    payZ used (fun v => wrap (F v) q) =
      wrap (fun x y z w => payZ used (fun v => F v x y z w)) q := by
  cases used
  · simp only [payZ,Bool.false_eq_true,if_false,two_mul,wrap_add]
  · rfl

theorem wrap_eight (q : List Quad) (F : Bool → Bool → Bool → Grid) :
    eightZ (fun a c r => wrap (F a c r) q) =
      wrap (fun x y z w => eightZ (fun a c r => F a c r x y z w)) q := by
  simp only [eightZ,wrap_add]

theorem pay_mul (y : Bool) (f : Bool → ℤ) (v t : ℤ) :
    payZ y (fun j => t * (f j * v)) = (t * payZ y f) * v := by
  cases y <;> simp only [payZ,Bool.false_eq_true,if_false,if_true] <;> ring

theorem eight_mul (f : Bool → Bool → Bool → ℤ) (v : ℤ) :
    eightZ (fun a c r => f a c r * v) = eightZ f * v := by simp only [eightZ,add_mul]

def tariff (u b d R : ℕ) (i o : Bool) (x y z w : ℕ) :=
  eightZ fun a c r =>
    PairLite.calcOrient b (first a c r o) x y z w *
      payZ (i || a || c || r) (fun v => term u b d v R (first i a c r) x y z w)

def stepInt (u b d R T L : ℕ) (i o : Bool) (a c r : Bool) (v : Bool) (x y z w : ℕ) :=
  PairLite.calcOrient b (first a c r o) x y z w *
    ((term u b d v R (first i a c r) x y z w : ℤ) * PairLite.series (T*PairLite.center b R x y z w) L)

theorem stepInt_eq (u b d R T L : ℕ) (i o a c r v : Bool) :
    gatherSum u b d v R T L (first i a c r) (first a c r o) =
      wrap (stepInt u b d R T L i o a c r v) (points b) := by
  rw [wrap_ok,gatherSum]
  apply congrArg (PairLite.totalCost b)
  funext x y z w
  simp only [stepInt,Nat.cast_mul]
  split
  · rename_i h
    rw [h,zero_mul]
  · rfl

theorem pooled_int (u b d R T L : ℕ) (i o : Bool) (h : Lifted u b R T L) :
    (pooled u b d R T L i o : ℤ) = wrap (fun x y z w =>
      tariff u b d R i o x y z w * PairLite.series (T*PairLite.center b R x y z w) L) (points b) := by
  simp only [pooled,eightCast,fromMix,payCast,liftedGather _ _ _ _ _ _ _ _ _ h,
    stepInt_eq,wrap_pay,wrap_eight]
  apply congrArg (fun F => wrap F (points b))
  funext x y z w
  simp only [stepInt,pay_mul,eight_mul,tariff]

def geom (x m : ℕ) :=
  if x=0 then 1 else if x=1 then m+1 else (x^(m+1)-1)/(x-1)

theorem geom_eq (x m : ℕ) : geom x m = PairLite.series x m := by
  unfold geom
  split
  · subst x
    cases m <;> simp [PairLite.series]
  split
  · subst x
    induction m with
    | zero => rfl
    | succ m ih => rw [PairLite.series,one_mul,← ih,add_comm 1]
  rename_i h0 h1
  have t : 1 < x := by omega
  have base (n : ℕ) : PairLite.series x n * (x-1)+1 = x^(n+1) := by
    induction n with
    | zero => simp [PairLite.series, Nat.sub_add_cancel (show 1≤x by omega)]
    | succ n ih =>
      rw [PairLite.series,pow_succ _ (n+1),← ih]
      calc
        _ = x*(PairLite.series x n * (x-1)) + ((x-1)+1) := by ring
        _ = _ := by rw [Nat.sub_add_cancel t.le]; ring
  rw [←base m,Nat.add_sub_cancel,Nat.mul_div_cancel _ (by omega)]

def seats (j : Bool) : ℕ := if j then 2 else 0
def held (i a c r : Bool) := (seats i + seats a) + (seats c + seats r)

def expand (i : Bool) (Z : ℤ) (A B C : Bool → ℤ) (F : Bool → ℕ → ℤ) :=
  let n := seats i
  let v0 := payZ i (fun v => F v n)
  let v1 := F false (n+2)
  let v2 := F false (n+4)
  let v3 := F false (n+6)
  let p := B false * C false
  let q := B true * C false + B false * C true
  let r := B true * C true
  Z * (A false * (p*v0 + q*v1 + r*v2) + A true * (p*v1 + q*v2 + r*v3))

theorem expand_eq (i : Bool) (Z : ℤ) (A B C : Bool → ℤ) (F : Bool → ℕ → ℤ) :
    eightZ (fun a c r => Z * (A a * (B c * C r)) *
      payZ (i || a || c || r) (fun v => F v (held i a c r))) =
    expand i Z A B C F := by
  cases i <;> simp only [eightZ,held,expand,seats,payZ,Bool.true_or,Bool.false_or,Bool.false_eq_true,if_true,if_false,Nat.reduceAdd] <;> ring

def remaining (d p j : ℕ) :=
  let f := PairLite.fall d j
  if f=0 then 0 else f*p^(d-j)

theorem mergeRemaining (d l h low high part : ℕ) :
    fused d l h low high part = remaining d (low+high) (l+h) * part := by
  simp only [fused,remaining]
  split_ifs <;> simp_all only [zero_mul,mul_zero]

open PairLite in
def sumOffers (u b : ℕ) (v : Bool) (R x y z w : ℕ) :=
  let s := starts u b
  let low := factorAt (decide (0<s)) (offer0 b v R x y z w) +
    factorAt (decide (1<s)) (offer1 b v R x y z w)
  let high := factorAt (decide (2<s)) (offer2 b v R x y z w) +
    factorAt (decide (3<s)) (offer3 b v R x y z w)
  low + high

open PairLite in
def fixed (u b : ℕ) (v : Bool) (R : ℕ) (i a c r : Bool) (x y z w : ℕ) :=
  let s := starts u b
  PairLite.reserve i (decide (0<s)) b (offer0 b v R x y z w) *
    (PairLite.reserve a (decide (1<s)) b (offer1 b v R x y z w) *
    (PairLite.reserve c (decide (2<s)) b (offer2 b v R x y z w) *
      PairLite.reserve r (decide (3<s)) b (offer3 b v R x y z w)))

theorem term_split (u b d : ℕ) (v : Bool) (R : ℕ) (i a c r : Bool) (x y z w : ℕ) :
    term u b d v R (first i a c r) x y z w =
      remaining d (sumOffers u b v R x y z w) (held i a c r) *
        fixed u b v R i a c r x y z w := by
  have role : PairLite.roleCount (first i a c r) false + PairLite.roleCount (first i a c r) true =
      held i a c r := by rfl
  simp only [term,mergeRemaining,role]
  have res : (first i a c r) 0 = i := rfl
  have res1 : (first i a c r) 1 = a := rfl
  have res2 : (first i a c r) 2 = c := rfl
  have res3 : (first i a c r) 3 = r := rfl
  simp only [res,res1,res2,res3,fixed,sumOffers] <;> rfl

theorem pull_fixed (y : Bool) (F K : Bool → ℕ) (h : y = false → K true = K false) :
    payZ y (fun v => ((F v * K v : ℕ) : ℤ)) =
      K false * payZ y (fun v => (F v : ℤ)) := by
  cases y
  · simp only [payZ,Bool.false_eq_true,if_false,h rfl,Nat.cast_mul]
    ring
  · simp only [payZ,if_true,Nat.cast_mul]
    exact mul_comm _ _

theorem pay_split (u b d R : ℕ) (i a c r : Bool) (x y z w : ℕ) :
    payZ (i || a || c || r) (fun v => term u b d v R (first i a c r) x y z w) =
      fixed u b false R i a c r x y z w *
        payZ (i || a || c || r) (fun v =>
          remaining d (sumOffers u b v R x y z w) (held i a c r)) := by
  simp only [term_split]
  apply pull_fixed (i || a || c || r)
    (fun v => remaining d (sumOffers u b v R x y z w) (held i a c r))
    (fun v => fixed u b v R i a c r x y z w)
  intro h
  simp only [Bool.or_eq_false_iff] at h
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := h
  simp only [fixed,PairLite.reserve,Bool.false_eq_true,if_false]

open PairLite in
def axis (b : ℕ) (u : Bool) (x : ℕ) :=
  signAxis u (decide (x≤FastRows.cap b))

open PairLite in
def fee (u b idx val : ℕ) (j : Bool) := PairLite.reserve j (decide (idx<starts u b)) b val

open PairLite in
def fastTariff (u b d R : ℕ) (i o : Bool) (x y z w : ℕ) :=
  let z₀ := axis b o w * fee u b 0 (offer0 b false R x y z w) i
  let A := fun a => axis b a x * fee u b 1 (offer1 b false R x y z w) a
  let B := fun c => axis b c y * fee u b 2 (offer2 b false R x y z w) c
  let C := fun r => axis b r z * fee u b 3 (offer3 b false R x y z w) r
  let F := fun v j => (remaining d (sumOffers u b v R x y z w) j : ℤ)
  if z₀=0 then 0 else expand i z₀ A B C F

theorem reorder_eight (g h j k s t a b : ℤ) :
    g*(h*(j*k)) * (s*(t*(a*b))) = (k*s) * ((g*t) * ((h*a) * (j*b))) := by
  ac_rfl

theorem fastTariff_eq (u b d R : ℕ) (i o : Bool) (x y z w : ℕ) :
    fastTariff u b d R i o x y z w = tariff u b d R i o x y z w := by
  have skipExpand (Z : ℤ) (A B C : Bool → ℤ) (F : Bool → ℕ → ℤ) :
      (if Z=0 then 0 else expand i Z A B C F) = expand i Z A B C F := by
    split
    · rename_i hz
      simp only [expand,hz,zero_mul]
    · rfl
  rw [fastTariff,skipExpand,←expand_eq,tariff]
  simp only [pay_split]
  apply congrArg eightZ
  funext a c r
  have orient : PairLite.calcOrient b (first a c r o) x y z w =
      axis b a x * (axis b c y * (axis b r z * axis b o w)) := rfl
  rw [orient,←mul_assoc _ (fixed u b false R i a c r x y z w : ℤ)]
  simp only [fixed,fee,Nat.cast_mul]
  exact congrArg (· * _) (reorder_eight _ _ _ _ _ _ _ _).symm

def applyPrice (u b d R T L : ℕ) (i o : Bool) (x y z w : ℕ) :=
  let t := fastTariff u b d R i o x y z w
  if t=0 then 0 else t * geom (T*PairLite.center b R x y z w) L

def fast (u b d R T L : ℕ) (i o : Bool) :=
  (wrap (applyPrice u b d R T L i o) (points b)).toNat

theorem fast_eq (u b d R T L : ℕ) (i o : Bool) (h : Lifted u b R T L) :
    fast u b d R T L i o = pooled u b d R T L i o := by
  rw [fast,← Int.toNat_natCast (pooled u b d R T L i o),pooled_int _ _ _ _ _ _ _ _ h]
  apply congrArg Int.toNat
  apply congrArg (fun F => wrap F (points b))
  funext x y z w
  simp only [applyPrice,geom_eq,fastTariff_eq]
  split
  · rename_i ht
    rw [ht,zero_mul]
  · rfl

def fastPrice (u b N d : ℕ) (i o : Bool) :=
  let R := fast u b d 1 1 (N-d) i o + 1
  (R,fast u b d R (R^(N+1)) (N-d) i o)

theorem fastPrice_eq (u b N d : ℕ) (i o : Bool)
    (h : ∀ R T, Lifted u b R T (N-d)) :
    fastPrice u b N d i o = price u b N d i o := by
  simp only [fastPrice,price,sparse_eq,fast_eq u b d _ _ (N-d) i o (h _ _)]

#print axioms fastPrice_eq

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather
