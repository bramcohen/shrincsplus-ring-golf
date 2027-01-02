import HeavySetEnd2752

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
open Contacts Batch Finset RankMask
open _root_.Alias29.Digest (Ticket)
open Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.JointPrice
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

section
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


def keepLayer (cut : ℕ) (l : Layer) := l.filter fun x => decide (2^cut ≤ x.2)
def dropLayer (cut : ℕ) (l : Layer) := l.filter fun x => decide (x.2 < 2^cut)

def reduced (r : Row) (cut : ℕ) : ℕ → Layer
  | 0 => initial r
  | t+1 => collect ((keepLayer cut (reduced r cut t)).flatMap (edges rankPrice r t))

def dropped (r : Row) (cut t : ℕ) := dropLayer cut (reduced r cut t)
def dropMass (r : Row) (cut t : ℕ) := value pendingWeight (dropped r cut t)

theorem value_split (f : State → ℚ) (cut : ℕ) (l : Layer) :
    value f l = value f (keepLayer cut l) + value f (dropLayer cut l) := by
  unfold keepLayer dropLayer
  induction l with
  | nil => simp [value]
  | cons v l ih =>
    by_cases h : 2^cut ≤ v.2
    · simp [List.filter_cons,h,not_lt.mpr h,value_cons,ih,add_assoc]
    · simp [List.filter_cons,h,lt_of_not_ge h,value_cons,ih,add_left_comm]

theorem drop_le (f : State → ℚ) (l : Layer) (B : ℚ)
    (h : ∀ v ∈ l, f v.1 ≤ B * pendingWeight v.1) :
    value f l ≤ B * value pendingWeight l := by
  induction l with
  | nil => simp [value]
  | cons v l ih =>
    rw [value_cons,value_cons,mul_add,mul_left_comm B (v.2 : ℚ)]
    exact add_le_add (mul_le_mul_of_nonneg_left (h v (by simp)) (Nat.cast_nonneg _))
      (ih fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem retained_step (r : Row) (A : Finset (Cell n)) (cut t : ℕ) (ht : t ≤ r.last) :
    value (onSet r A t) (keepLayer cut (reduced r cut t)) ≤
      value (onSet r A (t+1)) (reduced r cut (t+1)) := by
  rw [reduced,value_collect,set_step r A ht]
  exact value_edges _ (fun v _ => step_bound _ _ _ v.1 v.2 _ (set_nn _ _ _))

theorem dual_step (r : Row) (A : Finset (Cell n)) (cut t : ℕ) (ht : t ≤ r.last)
    (B : ℚ) (bound : ∀ v ∈ dropped r cut t, onSet r A t v.1 ≤ B * pendingWeight v.1) :
    value (onSet r A t) (reduced r cut t) ≤
      value (onSet r A (t+1)) (reduced r cut (t+1)) + B * dropMass r cut t := by
  rw [value_split _ cut]
  exact add_le_add (retained_step r A cut t ht) (drop_le _ _ _ bound)
end

section
variable {n j : ℕ} {k : Fin 3} {x : Ticket}


structure Budget (r : Row) (cut : ℕ) where
  growth : ℕ → ℚ
  B : ℕ → ℚ
  Z : ℕ → ℚ
  zero : Z 0 = 0
  finish : B (r.last+1) = 2
  nn : ∀ t ≤ r.last+1, 0 ≤ B t
  back : ∀ t ≤ r.last, B t = B (t+1) * growth t
  pay : ∀ t ≤ r.last, growth t * (Z t + dropMass r cut t) ≤ Z (t+1)

variable {r : Row} {cut : ℕ}

def Funded (b : Budget r cut) (A : Finset (Cell n)) :=
  ∀ t ≤ r.last, ∀ v ∈ dropped r cut t, onSet r A t v.1 ≤ b.B t * pendingWeight v.1

theorem dual (b : Budget r cut) (A : Finset (Cell n)) (h : Funded b A) :
    value (onSet r A 0) (initial r) ≤
      (∑ z ∈ A, retainedCell r (reduced r cut (r.last+1)) z) + 2 * b.Z (r.last+1) := by
  have go (t : ℕ) (ht : t ≤ r.last+1) :
      value (onSet r A 0) (initial r) ≤
        value (onSet r A t) (reduced r cut t) + b.B t * b.Z t := by
    induction t with
    | zero => simp [reduced,b.zero]
    | succ t ih =>
      have le : t ≤ r.last := by omega
      refine (ih le.step).trans ?_
      refine (add_le_add (dual_step r A cut t le _ (h t le)) le_rfl).trans ?_
      rw [add_assoc,← mul_add,add_comm (dropMass r cut t),b.back t le,mul_assoc]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (b.pay t le) (b.nn _ ht))
  simpa only [set_end,b.finish] using go (r.last+1) le_rfl

def paidCell (r : Row) (cut : ℕ) (z : Cell n) :=
  retainedCell r (reduced r cut (r.last+1)) z

theorem dual_loss (k : Fin 3) (hn : 0 < n) (hj : j < 44) (lo : 12 ≤ j)
    (b : Budget (rowFor k n j) cut) (h : ∀ A : Finset (Cell n), Funded b A) :
    let Y := paidCell (n:=n) (rowFor k n j) cut
    (∑ z : Cell n, (max (Y z) (2^256 * mass k hn hj z.val) - Y z)) ≤ 2*b.Z (j+1) := by
  exact envelope_loss (fun z : Cell n => mass k hn hj z.val) (paidCell (rowFor k n j) cut) (b.Z (j+1))
    (fun A => (set_initial k hn hj lo A).trans (dual b A (h A)))
end

variable {n j : ℕ} {k : Fin 3} {x : Ticket}


/-- Only these count invariants are needed for the rational growth bound. -/
structure Counts (r : Row) (s : State) : Prop where
  busy : s.busy ≤ s.count
  count : s.count ≤ r.lanes
  active : s.marks.active.length ≤ s.center

variable {r : Row} {s : State}

theorem Counts.reset (h : Counts r s) (t : ℕ) : Counts r (s.reset r t) := by
  unfold State.reset
  split
  · exact ⟨le_rfl,h.busy.trans h.count,h.active⟩
  · exact h

theorem split_length {l : List ℕ} {m : Marks} (h : m ∈ splitMarks l) :
    m.active.length ≤ l.length := by
  induction l generalizing m with
  | nil =>
    simp [splitMarks] at h
    subst m
    exact le_rfl
  | cons x xs ih =>
    rw [splitMarks,List.mem_flatMap] at h
    obtain ⟨a,ha,h⟩ := h
    have e := ih ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> simp only [List.length_cons] <;> omega

theorem one_slot (h : Counts r s) (a : Bool) (ha : s.slots r a ≠ 0) :
    s.busy + 1 ≤ s.count + a.toNat ∧ s.count + a.toNat ≤ r.lanes := by
  have hb := h.busy
  have hn := h.count
  cases a <;> simp [State.slots] at ha ⊢ <;> omega

theorem two_slots (h : Counts r s) (a c : Bool) (ha : s.slots r a ≠ 0)
    (hc : 0 < s.slots r c - (a == c).toNat) :
    s.busy + 2 ≤ s.count + (a.toNat + c.toNat) ∧
    s.count + (a.toNat + c.toNat) ≤ r.lanes := by
  have hb := h.busy
  have hn := h.count
  cases a <;> cases c <;> simp [State.slots] at ha hc ⊢ <;> omega

structure FitsMove (r : Row) (s : State) (i : ℕ) (v : Move) : Prop where
  busy : v.center + 2*v.pending.toNat ≤ s.count + v.added
  cap : s.count + v.added ≤ r.lanes
  marks : i + (if v.check = .join then 1 else 0) ≤ v.center
  old : v.check = .old → s.center ≤ v.center

theorem fits_activate (h : Counts r s) (t i next w : ℕ) (a : Bool)
    (lower : i ≤ next) (upper : next ≤ s.busy) {v : Move}
    (mem : v ∈ activate r t s i next w a) : FitsMove r s i v := by
  unfold activate at mem
  dsimp only at mem
  split at mem
  · simp at mem
  rename_i nz
  rcases List.mem_append.mp mem with direct|pair
  · have slot := one_slot h a nz
    split at direct
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at direct
      rcases direct with rfl|rfl|rfl <;> constructor <;> simp <;> omega
    · simp at direct
  · split at pair
    · obtain ⟨c,_,p⟩ := List.mem_flatMap.mp pair
      try dsimp only at p
      split at p
      · rename_i test
        have rest : 0 < s.slots r c - (a == c).toNat := by
          simp only [Bool.and_eq_true,decide_eq_true_eq] at test
          exact test.2
        have slot := two_slots h a c nz rest
        obtain rfl := List.mem_singleton.mp p
        constructor <;> simp <;> omega
      · simp at p
    · simp at pair

end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
