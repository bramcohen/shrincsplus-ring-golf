import Uniform2754ChainWarmProofTraceLagHornerPoolRoute
namespace WarmCore.Intake.Light.Lag.Horner.Choice.Pool
open Finset Polynomial WarmCore.Token
set_option maxHeartbeats 550000
set_option maxRecDepth 8000
noncomputable section

def Pays (f : ℕ → ℕ) (P : ℕ[X]) : Prop :=
  ∃ A : ℕ[X], Below A P ∧ ∀ x, f x = A.eval x

theorem cash (f : ℕ → ℕ) (P Q : ℕ[X]) (hf : Pays f P) (h : Below P Q) : Pays f Q := by
  obtain ⟨A,hA,ha⟩ := hf
  exact ⟨A,trans hA h,ha⟩

theorem void (P : ℕ[X]) : Pays (fun _ => 0) P :=
  ⟨0,zeroBelow _,by simp⟩

theorem scale {f : ℕ → ℕ} {P : ℕ[X]} (r : ℕ) (hf : Pays f P) :
    Pays (fun x => r*f x) (r*P) := by
  obtain ⟨A,hA,ha⟩ := hf
  exact ⟨r*A,mulLeft hA _,by simp [ha]⟩

theorem collect {n : ℕ} (P : ℕ[X]) (f : ℕ → ℕ → ℕ) (w : ℕ → ℕ)
    (h : ∀ i < n,Pays (fun x => f x i) (w i*P)) :
    Pays (fun x => accumulate (f x) n) (accumulate w n * P) := by
  induction n with
  | zero => exact void _
  | succ n ih =>
    obtain ⟨A,hA,ha⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨B,hB,hb⟩ := h n (by omega)
    simp only [accumulate,Nat.cast_add,add_mul]
    exact ⟨A+B,add hA hB,by simp [ha,hb]⟩

theorem routed (g c G C r n : ℕ) (P : ℕ[X]) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (h : ∀ t u a z, u≤G → u≤t → t-u≤g-G → z≤C → z≤a → a-z≤c-C →
      t+a≤n → n-(t+a)≤r → Pays (fun x => f x t u a z) P) :
    Pays (fun x => route g c G C r n (f x)) (count g c G C r n * P) := by
  unfold count route
  apply collect
  intro u hu
  apply collect
  intro v hv
  split
  · apply collect
    intro z hz
    apply collect
    intro w hw
    split
    · rw [mul_one]
      apply scale
      apply h <;> omega
    · exact void _
  · exact void _

theorem packed {N g c G C r : ℕ} (n : ℕ) (P : ℕ[X]) (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (hG : G ≤ g) (hC : C ≤ c) (hm : G+C ≤ 2) (hr : g+c+r ≤ N)
    (h : ∀ t u a z, u≤G → u≤t → t-u≤g-G → z≤C → z≤a → a-z≤c-C →
      t+a≤n → n-(t+a)≤r → Pays (fun x => f x t u a z) P) :
    Pays (fun x => route g c G C r n (f x)) ((cover N 2 (X:ℕ[X])).coeff n * P) := by
  apply cash _ _ _ (routed g c G C r n P f h)
  apply mul
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le (cover_bound n hG hC hm hr)
  exact ⟨w,by rw [hw,Nat.cast_add]⟩

#print axioms packed

theorem weighted (g c G C r n : ℕ) (P : ℕ[X]) (w : ℕ → ℕ → ℕ → ℕ → ℕ)
    (f : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ)
    (h : ∀ t u a z, u≤G → u≤t → t-u≤g-G → z≤C → z≤a → a-z≤c-C →
      t+a≤n → n-(t+a)≤r → Pays (fun x => f x t u a z) (w t u a z * P)) :
    Pays (fun x => route g c G C r n (f x)) (route g c G C r n w * P) := by
  unfold route
  apply collect
  intro u hu
  apply collect
  intro v hv
  split
  · apply collect
    intro z hz
    apply collect
    intro b hb
    split
    · rw [Nat.cast_mul,mul_assoc _ _ P]
      exact scale _ (h (u+v) u (z+b) z (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    · exact void _
  · exact void _


theorem observed {N L r A o D : ℕ} (hA : A≤r) (hD : D≤o)
    (hm : A+D≤3) (hr : r+o≤N) (hl : N≤L) :
    Pays (fun x => fingerprint x 1 N r A o D) (cover L 3 X) := by
  refine ⟨features N r A o D X, features_bound X hA hD hm hr hl, ?_⟩
  intro x
  simp [features,fingerprint,add_comm]

theorem late_paid {q k i g F G C : ℕ} (c a h d : ℕ)
    (hf : F≤ i) (hg : G≤g) (hF : F≤1) (hG : G≤1) (hC : C≤1)
    (hi : k+i+g≤q) :
    Pays (fun x => latePack x 1 q k i g c F G C a h d)
      ((cover (q-k) 2 (X:ℕ[X])).coeff a * cover (q-k) 3 (X:ℕ[X])) := by
  unfold latePack
  apply packed _ _ _ hf hg (by omega) (by omega)
  intro t u b z hu hut ht hz hzb hb htb hr
  split
  · dsimp only
    simp only [if_pos (by omega : F-u ≤ i-t ∧ i-t ≤ q-(k+a))]
    apply observed
    · omega
    · exact min_le_left _ _
    · split <;> omega
    · omega
    · omega
  exact void _

#print axioms late_paid

private theorem acc0 (f : ℕ → ℕ) (n : ℕ) (h : ∀ i, 0< i → f i = 0) :
    accumulate f (n+1) = f 0 := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih => rw [accumulate,ih,h (n+1) (by omega),add_zero]

private theorem acc_empty (f : ℕ → ℕ) (n : ℕ) (h : ∀ i,f i = 0) :
    accumulate f n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [accumulate,ih,h,add_zero]

theorem routeZero (g c G C b : ℕ) (f : ℕ → ℕ → ℕ → ℕ → ℕ) :
    route g c G C b 0 f = f 0 0 0 0 := by
  unfold route
  rw [acc0,acc0]
  · simp only [zero_add,le_refl,if_true]
    rw [acc0,acc0]
    · simp [comb]
    · intro w hw
      rw [if_neg (by omega)]
    · intro z hz
      apply acc_empty
      intro w
      rw [if_neg (by omega)]
  · intro v hv
    rw [if_neg (by omega)]
  · intro u hu
    apply acc_empty
    intro v
    rw [if_neg (by omega)]

theorem lateZero {q k i F : ℕ} (g c G C d : ℕ) (hf : F≤ i) (hi : k+i≤q) :
    latePack 0 1 q k i g c F G C 0 0 d = 1 := by
  rw [latePack,routeZero]
  simp [hf,show i≤q-k by omega,fingerprint]

def envelope (q k a : ℕ) : ℕ[X] :=
  (cover (q-k) 2 (X:ℕ[X])).coeff a * cover (q-k) 3 (X:ℕ[X])

theorem earlyPaid {q : ℕ} (k a h d : ℕ) (B : PriceBook) (s : Point)
    (hi : s.i+s.g+s.c≤q-s.k) (hf : s.F≤s.i) (hg : s.G≤s.g) (hc : s.C≤s.c)
    (hF : s.F≤1) (hG : s.G≤1) (hC : s.C≤1) (hk : k≤q) :
    Pays (fun x => earlyPack x 1 q d k a h B s)
      (earlyPack 0 1 q d k 0 0 B s * envelope q k a) := by
  unfold earlyPack
  dsimp only
  split
  · apply weighted
    intro t u b z hu hut ht hz hzb hb htb hr
    rw [lateZero _ _ _ _ _ hf (by omega),mul_one]
    apply scale
    exact late_paid _ _ _ _ hf (by omega) hF (by omega) (by omega) (by omega)
  exact void _

#print axioms earlyPaid


private theorem acc_le {n k : ℕ} {f g : ℕ → ℕ}
    (h : ∀ i < n, f i ≤ g i * k) : accumulate f n ≤ accumulate g n * k := by
  induction n with
  | zero => simp [accumulate]
  | succ n ih =>
    rw [accumulate,accumulate,add_mul]
    exact add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem route_le {g c G C r n k N : ℕ} (f : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hG : G≤g) (hC : C≤c) (hm : G+C≤2) (hr : g+c+r≤N)
    (h : ∀ t u a z, u≤G → u≤t → t-u≤g-G → z≤C → z≤a → a-z≤c-C →
      t+a≤n → n-(t+a)≤r → f t u a z ≤ k) :
    route g c G C r n f ≤ (cover N 2 (X:ℕ[X])).coeff n * k := by
  apply le_trans _ (Nat.mul_le_mul_right k (cover_bound n hG hC hm hr))
  unfold count route
  apply acc_le
  intro u hu
  apply acc_le
  intro v hv
  split
  · apply acc_le
    intro z hz
    apply acc_le
    intro w hw
    split
    · rw [mul_one]
      apply Nat.mul_le_mul_left
      apply h <;> omega
    · simp
  · simp

def best (B : PriceBook) (n : ℕ) := (range (n+1)).sup (B n)
noncomputable def spread (q k j : ℕ) (B : PriceBook) :=
  if j≤k ∧ k-j<26 then (cover (q-j) 2 (X:ℕ[X])).coeff (k-j) * best B (k-j) else 0

theorem front_bound {q : ℕ} (k d : ℕ) (B : PriceBook) (s : Point)
    (hi : s.i+s.g+s.c≤q-s.k) (hf : s.F≤s.i) (hg : s.G≤s.g) (hc : s.C≤s.c)
    (hG : s.G≤1) (hC : s.C≤1) (hk : k≤q) :
    earlyPack 0 1 q d k 0 0 B s ≤ spread q k s.k B := by
  unfold earlyPack spread
  dsimp only
  split
  · apply route_le _ hg hc (by omega) (by omega)
    intro t u b z hu hut ht hz hzb hb htb hr
    rw [lateZero _ _ _ _ _ hf (by omega),mul_one]
    exact le_sup (f:=B (k-s.k)) (mem_range.mpr (by omega : t<k-s.k+1))
  exact le_rfl

#print axioms front_bound

open Uniform2754.Small.Packed (limb polynomial_limb)
def payout (n m j : ℕ) :=
  let b := cover n m (1:ℕ)+1
  limb b (cover n m b) j

theorem evaluate (n m b : ℕ) : (cover n m (X:ℕ[X])).eval b = cover n m b := by
  simp [cover]

theorem payoutEq (n m j : ℕ) : payout n m j = (cover n m (X:ℕ[X])).coeff j := by
  unfold payout
  dsimp only
  rw [←evaluate n m (cover n m (1:ℕ)+1)]
  exact polynomial_limb _ _ (by rw [evaluate];omega) _

theorem envelopeEq (q k a p : ℕ) :
    (envelope q k a).coeff p = payout (q-k) 2 a * payout (q-k) 3 p := by
  rw [payoutEq,payoutEq,envelope,coeff_natCast_mul,Nat.cast_id]

#print axioms envelopeEq
