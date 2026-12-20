import Uniform2754ChainRepairGapLoadBand

/-! Exact least nonnegative fee for each of the five tilts in the shared gap calculation. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Fold

def tilt (t : Fin 5) : ℚ :=
  match t.val with
  | 0 => 1/125
  | 1 => 1/100
  | 2 => 7/500
  | 3 => 2/125
  | _ => 9/500

theorem tiltPos : ∀ t, 0 < tilt t := by decide +kernel

def cap (M : ℕ → ℚ) (p : ℚ) : ℕ → ℚ
  | 0 => max 0 (M 0)
  | d+1 => max (cap M p d) (M (d+1) / p^(d+1))

theorem cap_le {M : ℕ → ℚ} {p : ℚ} (hp : 0 < p) (n : ℕ) (q : ℚ) :
    cap M p n ≤ q ↔ 0 ≤ q ∧ ∀ d ≤ n, M d ≤ q*p^d := by
  induction n with
  | zero => simp [cap]
  | succ n ih =>
    rw [cap, max_le_iff, ih, div_le_iff₀ (pow_pos hp _)]
    constructor
    · rintro ⟨⟨hq,b⟩,last⟩
      refine ⟨hq,fun d hd => ?_⟩
      rcases Nat.eq_or_lt_of_le hd with rfl|lt
      · exact last
      · exact b d (Nat.le_of_lt_succ lt)
    · rintro ⟨hq,b⟩
      exact ⟨⟨hq,fun d hd => b d (Nat.le_succ_of_le hd)⟩,b _ le_rfl⟩

noncomputable def fee (n : ℕ) (k : Fin 3) (j : ℕ) (t : Fin 5) (s : Tier) : ℚ :=
  cap (forecast n k j s) (tilt t) n

theorem feeSpec (n : ℕ) (k : Fin 3) (j : ℕ) (t : Fin 5) (s : Tier) :
    0 ≤ fee n k j t s ∧ ∀ d ≤ n, forecast n k j s d ≤ fee n k j t s * tilt t ^ d :=
  (cap_le (M := forecast n k j s) (tiltPos t) n _).mp le_rfl

theorem feeLeast (n : ℕ) (k : Fin 3) (j : ℕ) (t : Fin 5) (s : Tier)
    {q : ℚ} (hq : 0 ≤ q) (bound : ∀ d ≤ n, forecast n k j s d ≤ q * tilt t ^ d) :
    fee n k j t s ≤ q :=
  (cap_le (tiltPos t) n q).mpr ⟨hq,bound⟩

/-- Compute all degrees up to N together. Only the previous row is needed. -/
def row (N : ℕ) : ℕ → (ℕ → ℕ) → Array ℕ
  | 0, _ => Array.ofFn fun d : Fin (N+1) => if d.val = 0 then 1 else 0
  | m+1, f =>
    let a := row N m (fun i => f (i+1))
    Array.ofFn fun d : Fin (N+1) =>
      a.getD d.val 0 + d.val * f 0 * a.getD (d.val-1) 0

private theorem lookup {N : ℕ} (f : Fin (N+1) → ℕ) {d : ℕ} (hd : d ≤ N) :
    (Array.ofFn f).getD d 0 = f ⟨d,Nat.lt_succ_of_le hd⟩ := by
  simp [Array.getD, Nat.lt_succ_of_le hd]

theorem row_eq (N m : ℕ) (f : ℕ → ℕ) {d : ℕ} (hd : d ≤ N) :
    ((row N m f).getD d 0 : ℚ) = Envelope.coeff m (fun i => (f i : ℚ)) d := by
  induction m generalizing f d with
  | zero =>
    rw [row,lookup _ hd]
    cases d <;> simp [Envelope.coeff]
  | succ m ih =>
    rw [row,lookup _ hd]
    cases d with
    | zero =>
      simp only [zero_mul,add_zero]
      rw [ih _ hd]
      cases m <;> rfl
    | succ d =>
      simp only [Nat.succ_sub_one,Nat.cast_add,Nat.cast_mul,Nat.cast_succ]
      rw [ih _ hd,ih _ (by omega),Envelope.coeff]

def rate (s : Tier) (i : ℕ) : ℕ :=
  if i < s.high then 8 else if i < s.high+s.mid then 4 else if i < s.recent then 2 else 1

theorem rate_eq (s : Tier) :
    (fun i => (rate s i : ℚ)) = Envelope.rates s.high s.mid s.recent := by
  funext i
  unfold rate Envelope.rates
  split_ifs <;> norm_num

def evalFee (n : ℕ) (scale : ℚ) (t : Fin 5) (s : Tier) : ℚ :=
  let a := row n n (rate s)
  cap (fun d => 2*(a.getD d 0 : ℚ)*scale^d) (tilt t) n

theorem evalFee_eq (n : ℕ) (k : Fin 3) (j : ℕ) (t : Fin 5) (s : Tier) :
    evalFee n (degreeScale k.val (j+1)/2048) t s = fee n k j t s := by
  unfold evalFee fee
  dsimp only
  suffices ∀ M L : ℕ → ℚ, (∀ d ≤ n, M d = L d) → cap M (tilt t) n = cap L (tilt t) n by
    apply this
    intro d hd
    rw [row_eq _ _ _ hd,rate_eq]
    rfl
  intro M L eq
  apply le_antisymm
  · have b := (cap_le (M := L) (tiltPos t) n _).mp le_rfl
    exact (cap_le (tiltPos t) n _).mpr ⟨b.1,fun d hd => (eq d hd).le.trans (b.2 d hd)⟩
  · have b := (cap_le (M := M) (tiltPos t) n _).mp le_rfl
    exact (cap_le (tiltPos t) n _).mpr ⟨b.1,fun d hd => (eq d hd).ge.trans (b.2 d hd)⟩

#print axioms evalFee_eq
#print axioms row_eq
#print axioms tiltPos
#print axioms cap_le
#print axioms feeSpec
#print axioms feeLeast
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Fold
