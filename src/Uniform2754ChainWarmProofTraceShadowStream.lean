import Uniform2754ChainWarmProofTraceShadowDomain
import Uniform2754ChainWarmProofTraceShadowTrace

namespace WarmCore.Intake.Shadow
open Token
set_option exponentiation.threshold 2048

def Cell.index (z : Cell) := if z.F = 1 then z.k+z.i+1+z.k else z.k

theorem Cell.index_lt (z : Cell) : z.index < width (z.k+z.i) := by
  unfold Cell.index width
  split <;> omega

def joined (D : Cube) : Cube := fun l n t => Packet.join (D l n t) l
def bounded (D : Cube) : Cube := fun l n t => Packet.bound (D l n t) l

/-- All data that determine the formal rows are independent of q. -/
def machineRow (N : ℕ) (ρ : ℕ → ℚ) (hr : ∀ n, 1 ≤ ρ n)
    (D : ℕ → Cube) (n : ℕ) (z : Cell) : Row Cell Cell.size z :=
  transition Cell.mk (fun _ _ _ _ _ _ _ => rfl) N (z.k+z.i) z.g z.c z.G z.C
    (x := z) (size := Cell.size) rfl (hr n) (slotRate (z.k+z.i) z.index (D n (z.k+z.i)))
    (slotRate_nonneg _ _ _)

namespace Stream
variable (S : Stream) (D : ℕ → Cube)

/-- State identities and two checks supplied by the stream guards. -/
structure Checked : Prop where
  ratio : ∀ n, S.a n ≤ S.b n
  root : S.W 0 = Flow.start S.digit S.u S.q S.early S.late
  step : ∀ n, n < 6 → ∀ z : Cell, z.get (S.W (n+1)) =
    if z.k+z.i > 9 then 0 else
      z.get (Flow.trim S.late (Flow.price (S.samples n) (joined (D n))))
  fit : ∀ n, n < 6 → ∀ k i g F G, Valid S.q k i g F G →
    foldAge (S.W n) S.q (S.a n) (S.b n) 1 k i g F G < large
  enough : ∀ n, n < 6 → ∀ l i g F G, Valid S.q l i g F G → l ≤ 9 →
    Flow.enough (S.samples n) (bounded (D n)) l i g F G = true

def stateAt (n : ℕ) (z : Cell) : ℚ :=
  if n ≤ 6 then z.get (restrictW S.q (S.W n)) else 0

def sampleAt (n : ℕ) (s : Slot) : ℚ :=
  if n < 6 then s.get (restrictV S.q (S.samples n)) else 0

def ratio (n : ℕ) := (S.b n : ℚ) / S.a n

def cubeAt (n : ℕ) (z : Cell) : LinearRow Slot :=
  cubeRow Slot.mk (z.k+z.i) z.g z.c z.G z.C (D n (z.k+z.i)) z.index

variable {S D}

theorem Checked.one_le (H : S.Checked D) (n : ℕ) : 1 ≤ S.ratio n :=
  (one_le_div (by exact_mod_cast S.ha n : (0:ℚ) < S.a n)).mpr (by exact_mod_cast H.ratio n)

def Checked.ages (H : S.Checked D) (N n : ℕ) (s : Slot) : LinearRow Cell :=
  paddedAge N S.q (s.k+s.i+s.g) s.m (H.one_le n)
    (fun c C => ⟨s.k,s.i,s.g,c,s.F,s.G,C⟩)

theorem Checked.factor (H : S.Checked D) (N n : ℕ) (z : Cell) (W : Cell → ℚ) :
    (machineRow N S.ratio H.one_le D n z).applyQ S.q W =
      (cubeAt D n z).eval (fun s => (H.ages N n s).eval W) :=
  transition_factor Cell.mk (fun _ _ _ _ _ _ _ => rfl) N (z.k+z.i) z.g z.c z.G z.C
    (x := z) (size := Cell.size) rfl (H.one_le n) S.q (D n (z.k+z.i)) z.index
    Slot.mk (H.ages N n) (fun _ _ _ _ _ _ => rfl) W

theorem Checked.age_eq (H : S.Checked D) {N n : ℕ} (hq : S.q ≤ N)
    (hn : n < 6) (s : Slot) (hv : Valid S.q s.k s.i s.g s.F s.G) :
    (H.ages N n s).eval (S.stateAt n) =
      exactSample (S.W n) S.q (S.a n) (S.b n) s.k s.i s.g s.F s.G s.m := by
  exact unpack_age_valid hq hv _ _ _ (S.ha n) (H.one_le n) Cell.mk (S.W n)
    (S.stateAt n) (fun _ _ _ _ _ _ _ => if_pos (by omega)) (H.fit n hn _ _ _ _ _ hv)

theorem cube_eq (D : ℕ → Cube) {n : ℕ} (hn : n < 6)
    (z : Cell) (hv : InLoad S.q z.k z.i z.g z.c z.F z.G z.C) :
    (cubeAt D n z).eval (S.sampleAt n) =
      (rawFee (z.k+z.i) (entries (S.samples n) (z.k+z.i) z.g z.c z.G z.C)
        (D n (z.k+z.i)) z.index : ℚ) / ↑(2^500 : ℕ) := by
  unfold cubeAt
  rw [eval_cubeRow Slot.mk _ _ _ _ _ _ _ (restrictV S.q (S.samples n)) _
    (fun _ _ _ _ _ _ => if_pos hn), raw_restrict hv.1]

theorem stateAt_nonneg (S : Stream) (n : ℕ) (z : Cell) : 0 ≤ S.stateAt n z := by
  unfold stateAt
  split <;> simp

theorem sampleAt_nonneg (S : Stream) (n : ℕ) (s : Slot) : 0 ≤ S.sampleAt n s := by
  unfold sampleAt
  split <;> simp

theorem start_nonneg (S : Stream) (N : ℕ) (z : Cell) :
    0 ≤ evalK N S.p S.q z.size (S.seed z) := by
  have hp : 0 ≤ S.p := div_nonneg (sub_nonneg.mpr (by exact_mod_cast S.hu.le))
    (Nat.cast_nonneg _)
  exact mul_nonneg (pow_nonneg hp _) (Finset.sum_nonneg fun d _ =>
    mul_nonneg (S.seed_nonneg z d) (Nat.cast_nonneg _))

theorem Checked.retained (H : S.Checked D) (n : ℕ) (z : Cell) :
    Gap S.late (S.stateAt n z) := by
  unfold stateAt Cell.get restrictW
  split
  · split
    · cases n with
      | zero =>
        rw [H.root]
        exact start_gap _ _ _ _ _ _ _ _ _ _ _ _
      | succ n =>
        have e := H.step n (by omega) z
        unfold Cell.get at e
        rw [e]
        split
        · left; simp
        · exact trim_gap _ _ _ _ _ _ _ _ _
    · left; simp
  · exact Or.inl rfl

theorem Checked.fee (H : S.Checked D) (n : ℕ) (z : Cell) :
    S.stateAt (n+1) z ≤ (cubeAt D n z).eval (S.sampleAt n) + 1 := by
  have hp : 0 ≤ (cubeAt D n z).eval (S.sampleAt n) + 1 :=
    add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (S.sampleAt_nonneg _ _)
      ((cubeAt D n z).pos j)) zero_le_one
  by_cases hn : n < 6
  · rw [stateAt, if_pos (by omega), Cell.get, restrictW]
    split
    next hv =>
      have e := H.step n hn z
      unfold Cell.get at e
      rw [e]
      split
      · simpa using hp
      next hl =>
        rw [cube_eq D hn z hv]
        apply trim_price_upper
        exact fee_slot_of_enough _ (D n) _ _ _ _ _ (le_of_not_gt hl)
          (H.enough n hn _ _ _ _ _ hv.1 (le_of_not_gt hl)) z.index z.index_lt
    · simpa using hp
  · rw [stateAt, if_neg (by omega)]
    exact hp

def Checked.rounded (H : S.Checked D) {N : ℕ} (hq : S.q ≤ N) :
    RoundedTrace (machineRow N S.ratio H.one_le D) Slot S.q S.late
      (fun z => evalK N S.p S.q z.size (S.seed z)) where
  state := S.stateAt
  sample := S.sampleAt
  age := H.ages N
  cube := cubeAt D
  factor := H.factor N
  ageGap := fun n s => paddedAge_gap _ _ _ _ (H.one_le n) _
  retained := H.retained
  initial := by
    intro z
    rw [stateAt, if_pos (Nat.zero_le _), Cell.get, restrictW, H.root]
    split
    · exact start_upper _ _ _ _ _ _ _ _ _ _ _ _ _ S.hu
    · rw [Nat.cast_zero]
      exact add_nonneg (start_nonneg _ _ _) zero_le_one
  zero := by
    intro n s hz
    unfold sampleAt Slot.get restrictV
    split
    next hn =>
      split
      next hv =>
        rw [H.age_eq hq hn s hv] at hz
        exact sample_zero _ _ _ _ _ _ _ _ _ _ (S.ha n) hz
      · simp
    · rfl
  ceilSample := by
    intro n s
    have hp : 0 ≤ (H.ages N n s).eval (S.stateAt n) + 1 :=
      add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (S.stateAt_nonneg _ _)
        ((H.ages N n s).pos j)) zero_le_one
    unfold sampleAt Slot.get restrictV
    split
    next hn =>
      split
      next hv =>
        rw [H.age_eq hq hn s hv]
        exact sample_upper _ _ _ _ _ _ _ _ _ _ (S.ha n)
      · simpa using hp
    · exact hp
  nonneg := S.sampleAt_nonneg
  ceilFee := H.fee

#print axioms Checked.rounded
end Stream
end WarmCore.Intake.Shadow
