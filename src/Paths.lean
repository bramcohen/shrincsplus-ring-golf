import Whole
import Mathlib.Data.Nat.ModEq
open ShrincsGolfCandidate.CodeW
namespace Whole2049
set_option maxHeartbeats 1000000

def node (o y k : ℕ) := (o * 2^k + y / 2^(3-k)) % 2049

variable {r U : ℕ} {S : Set Choice}
theorem length3 (a : 2 ≤ r) (b : r ≤ 12) : roundL r = 3 := by
  unfold roundL
  split_ifs <;> omega

theorem follow (a : 2 ≤ r) (b : r ≤ 12) (o y k : ℕ) (hk : k < 3) :
    step r k (node o y k) (y / 2^(2-k) % 2) = node o y (k+1) := by
  have e (x z : ℕ) : step r k x z = (2*x+z)%2049 := by
    simp [step,next,a,b,show 1 ≤ r by omega]
  rw [e]
  unfold node
  have m (x z : ℕ) : (2*(x%2049)+z)%2049 = (2*x+z)%2049 :=
    ((Nat.ModEq.refl 2).mul (Nat.mod_modEq x 2049)).add (Nat.ModEq.refl z)
  rw [m]
  congr 1
  interval_cases k <;> norm_num <;> omega

theorem sibling (a : 2 ≤ r) (b : r ≤ 12) (t : Choice) (d y : ℕ) (hd : d < 3)
    (h : agr 3 d (t.leaf r) y) (g : ¬agr 3 (d+1) (t.leaf r) y) :
    sib U t r d = node (ownerAt U t r) y (d+1) := by
  have l := Mean.leaf_lt t r
  rw [length3 a b] at l
  have j : 1 - bit t r d = y / 2^(2-d) % 2 := by
    unfold bit
    unfold agr at h g
    rw [length3 a b]
    interval_cases d <;> norm_num at * <;> omega
  rw [sib,j,← follow a b _ _ d hd]
  unfold agr at h
  unfold pos
  cases d with
  | zero =>
    simp [through, node,step, a, length3 a b]
    omega
  | succ k =>
    suffices ∀ i, 0 < i → i ≤ 3 → through t r (ownerAt U t r) i =
        node (ownerAt U t r) (t.leaf r) i by
      rw [this _ (by omega) hd.le]
      simp only [node,h]
    intro i hi hi'
    induction i with
    | zero => omega
    | succ i ih =>
      rw [through, bit, length3 a b,show 3-(i+1)=2-i by omega,←follow a b _ _ i (by omega)]
      by_cases hh : 0 < i
      · rw [ih hh (by omega)]
      · have e : i = 0 := by omega
        subst i
        simp [through,node,step,a,length3 a b]
        omega

def missing (U : ℕ) (S : Set Choice) (t : Choice) (r d y : ℕ) :=
  ∀ j, d ≤ j → j < 3 →
    let x := node (ownerAt U t r) y (j+1)
    ¬visit U S r (j+1) x ∧ ¬sent U S r j x (if j=d then t.digit r d else 0)

theorem drain (a : 2 ≤ r) (b : r ≤ 12) (t : Choice) (d y : ℕ)
    (m : missing U S t r d y) (k : ℕ) (hk : d < k) (hl : k ≤ 3)
    (w : Known U S r k (node (ownerAt U t r) y k)) :
    Known U S (r+1) 0 (node (ownerAt U t r) y 3) := by
  generalize eq : 3-k = n
  induction n generalizing k with
  | _ =>
    have nv := (m (k-1) (by omega) (by omega)).1
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at nv
    cases w with
    | seen v => exact (nv v).elim
    | lower hr f => rwa [length3 a b] at f
    | merge hr low f =>
      rw [length3 a b] at low
      have ns := (m k hk.le low).2
      rw [if_neg (by omega : k ≠ d)] at ns
      rw [←follow a b _ _ k low] at ns
      have e := f _ (Nat.mod_lt _ (by decide : 0 < 2)) ns
      rw [follow a b _ _ k low] at e
      first | omega | (rename_i n ih; exact ih (k+1) (by omega) low e (by omega))

-- A depth budget of 43 covers even the earliest child used in an
-- orphan obligation (round 3, depth 1).
def scan (U : ℕ) (S : Set Choice) : ℕ → ℕ → ℕ → ℕ → Prop
  | 0, r, d, x => visit U S r d x
  | n+1, r, d, x =>
    visit U S r d x ∨
    (r < 14 ∧ d = roundL r ∧ scan U S n (r+1) 0 x) ∨
    (r < 14 ∧ d < roundL r ∧
      ∀ z < 2, ¬sent U S r d (step r d x z) 0 →
        scan U S n r (d+1) (step r d x z))

theorem scanExact (n d x : ℕ) (hr : 2 ≤ r) (limit : 4*(14-r) ≤ n+d) :
    Known U S r d x ↔ scan U S n r d x := by
  induction n generalizing r d x with
  | zero =>
    rw [scan]
    refine ⟨?_, Known.seen⟩
    intro w
    cases w with
    | seen v => exact v
    | lower h _ => unfold roundL at limit; split_ifs at limit <;> omega
    | merge h k _ => unfold roundL at k; split_ifs at k <;> omega
  | succ n ih =>
    rw [scan]
    constructor
    · intro w
      cases w with
      | seen v => exact Or.inl v
      | lower h f =>
        refine Or.inr (Or.inl ⟨h,rfl,(ih 0 x (by omega) ?_).mp f⟩)
        unfold roundL at limit
        split_ifs at limit <;> omega
      | merge h k f =>
        exact Or.inr (Or.inr ⟨h,k,fun z hz ns =>
          (ih _ _ hr (by omega)).mp (f z hz ns)⟩)
    · rintro (v|⟨h,rfl,f⟩|⟨h,k,f⟩)
      · exact .seen v
      · refine .lower h ((ih 0 x (by omega) ?_).mpr f)
        unfold roundL at limit
        split_ifs at limit <;> omega
      · exact .merge h k fun z hz ns => (ih _ _ hr (by omega)).mpr (f z hz ns)

def orphan (U : ℕ) (S : Set Choice) (r x : ℕ) :=
  ¬visit U S r 0 x ∧
    ∀ z < 2, sent U S r 0 (step r 0 x z) 0 ∨ scan U S (4*(14-r)-1) r 1 (step r 0 x z)

theorem charge (a : 2 ≤ r) (b : r ≤ 12) (t : Choice) (d y : ℕ) (hd : d < 3)
    (h : agr 3 d (t.leaf r) y) (g : ¬agr 3 (d+1) (t.leaf r) y)
    (f : full U S t) (m : missing U S t r d y) :
    orphan U S (r+1) (node (ownerAt U t r) y 3) := by
  have w := f.1 r (by omega) d (by rwa [length3 a b])
  rw [sibling a b t d y hd h g] at w
  have ns := (m d le_rfl hd).2
  rw [if_pos rfl] at ns
  have j := drain a b t d y m (d+1) (by omega) hd (w.resolve_left ns)
  have nv : ¬visit U S (r+1) 0 (node (ownerAt U t r) y 3) := by
    rintro ⟨p,hp,eq⟩
    apply (m 2 (by omega) (by decide)).1
    refine ⟨p,hp,?_⟩
    change ownerAt U p (r+1) = _ at eq
    rwa [boundary,length3 a b] at eq
  refine ⟨nv,?_⟩
  generalize ek : 0 = k at j
  cases j with
  | seen v => subst_vars; exact (nv v).elim
  | lower hr w => unfold roundL at ek; split_ifs at ek
  | merge hr low all =>
    subst_vars
    intro z hz
    exact or_iff_not_imp_left.mpr fun ns =>
      (scanExact _ _ _ (by omega) (by omega)).mp (all z hz ns)

def hole (U : ℕ) (S : Set Choice) (t : Choice) (r : ℕ) :=
  ∃ d < 3, ∃ y < 8, agr 3 d (t.leaf r) y ∧ ¬agr 3 (d+1) (t.leaf r) y ∧
    missing U S t r d y

theorem holes (t : Choice) : ¬body U S t ↔ ∃ r, 2 ≤ r ∧ r ≤ 12 ∧ hole U S t r := by
  simp only [body,hole,missing,node,not_forall,exists_prop,not_exists,not_and,not_or,
    show ∀ j : ℕ, 3-(j+1)=2-j by intro; omega]

-- Backwards price. An orphan is an unvisited root reconstructed from
-- both children. Each missing path has to spend one such root.
def guarded (U : ℕ) (S : Set Choice) (t : Choice) (r : ℕ) :=
  ∀ d < 3, ∀ y < 8, agr 3 d (t.leaf r) y → ¬agr 3 (d+1) (t.leaf r) y →
    missing U S t r d y → orphan U S (r+1) (node (ownerAt U t r) y 3)

def charged (U : ℕ) (S : Set Choice) (t : Choice) :=
  (∃ r, 2 ≤ r ∧ r ≤ 12 ∧ hole U S t r) ∧
  ∀ r, 2 ≤ r → r ≤ 12 → guarded U S t r

theorem repairCharged (t : Choice) (h : repair U S t) : charged U S t := by
  refine ⟨(holes t).mp h.2,?_⟩
  intro r a b d hd y _ e g
  exact charge a b t d y hd e g h.1

theorem price (U q : ℕ) : mass repair U q ≤ mass charged U q := by
  classical
  apply umean_mono
  intro H
  apply umean_mono
  intro t
  exact Aligned.indicator (repairCharged t)

theorem combined (U q : ℕ) :
    mass full U q ≤ mass body U q + mass charged U q := by
  rw [splitMass]
  exact add_le_add (mainLe U q) (price U q)

#print axioms combined

#print axioms scanExact
#print axioms price
end Whole2049
