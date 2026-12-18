import Divergence

open LocalComparison Divergence

namespace Coupling

variable (p : ℕ → ℕ → Bool) (t : ℕ → Bool)

def flipBit (i x : ℕ) (b : Bool) := (b ^^ p i x) ^^ t i

@[simp] theorem flip_twice (i x : ℕ) (b : Bool) :
    flipBit p t i x (flipBit p t i x b) = b := by
  unfold flipBit
  cases p i x <;> cases t i <;> cases b <;> rfl

def emit (i x : ℕ) : List Bool → List Bool
  | [] => []
  | b :: s => flipBit p t i x b :: emit (i+1) ((2*x+b.toNat)%2049) s

/-- Decoding advances the state using the recovered helper bit. -/
def recover (i x : ℕ) : List Bool → List Bool
  | [] => []
  | a :: s =>
    let b := flipBit p t i x a
    b :: recover (i+1) ((2*x+b.toNat)%2049) s

@[simp] theorem emit_length (i x : ℕ) (s : List Bool) :
    (emit p t i x s).length = s.length := by
  induction s generalizing i x <;> simp_all [emit]

@[simp] theorem recover_emit (i x : ℕ) (s : List Bool) :
    recover p t i x (emit p t i x s) = s := by
  induction s generalizing i x <;> simp_all [emit,recover]

@[simp] theorem emit_recover (i x : ℕ) (s : List Bool) :
    emit p t i x (recover p t i x s) = s := by
  induction s generalizing i x <;> simp_all [emit,recover]

theorem bijective (i x : ℕ) : Function.Bijective (emit p t i x) :=
  ⟨Function.LeftInverse.injective (recover_emit p t i x),
   Function.RightInverse.surjective (emit_recover p t i x)⟩

def fixedEquiv (i x n : ℕ) :
    {s : List Bool // s.length = n} ≃ {s : List Bool // s.length = n} where
  toFun s := ⟨emit p t i x s.val, by simp [s.property]⟩
  invFun s := ⟨recover p t i x s.val, by
    rw [← emit_length p t i x (recover p t i x s.val), emit_recover, s.property]⟩
  left_inv s := Subtype.ext (recover_emit p t i x s.val)
  right_inv s := Subtype.ext (emit_recover p t i x s.val)

theorem emit_append (i x : ℕ) (s u : List Bool) :
    emit p t i x (s ++ u) = emit p t i x s ++ emit p t (i+s.length) (walk x s) u := by
  induction s generalizing i x with
  | nil => simp [walk,emit]
  | cons b s ih => simp [emit,ih,walk, Nat.add_assoc, Nat.add_comm 1]

def segment (i : ℕ) : ℕ → List Bool
  | 0 => []
  | n+1 => t i :: segment (i+1) n

@[simp] theorem segment_length (i n : ℕ) : (segment t i n).length = n := by
  induction n generalizing i <;> simp_all [segment]

variable (z : ℕ → ℕ)
  (route : ∀ j, z (j+1) = (2*z j+(t j).toNat)%2049)

def predict (i x : ℕ) : Bool := decide (required x (z (i+11)) / 1024 = 1)

include route

theorem follow (i n : ℕ) : walk (z i) (segment t i n) = z (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [segment,walk,← route,ih,show i+1+n = i+(n+1) by omega]

theorem local_prediction (i x : ℕ) (hx : x < 2049) (b : Bool) (s : List Bool)
    (h : s.length ≤ 10) (meet : walk x (b::s) = z (i+(b::s).length)) :
    b = predict z i x := by
  have e := forcedEarly x _ hx b s (segment t (i+(b::s).length) (10-s.length))
    (by rw [segment_length]; omega) meet
  rw [follow t z route,show i+(b::s).length+(10-s.length) = i+11 by simp; omega] at e
  unfold predict
  rw [← e]
  cases b <;> rfl

theorem short_run (i x : ℕ) (hx : x < 2049) (s : List Bool)
    (meet : walk x s = z (i+s.length)) (h : s.length ≤ 11) :
    emit (predict z) t i x s = segment t i s.length := by
  induction s generalizing i x with
  | nil => rfl
  | cons b s ih =>
    have pred := local_prediction t z route i x hx b s (by simp at h; omega) meet
    rw [walk, List.length_cons,show i+(s.length+1) = i+1+s.length by omega] at meet
    rw [emit,List.length_cons,segment,ih _ _ (Nat.mod_lt _ (by decide)) meet
      (by simp at h; omega)]
    simp [flipBit,← pred]

/-- A meeting at the end of any prefix forces the last k emitted bits to agree
with the target, for every k up to 11 (in particular for k = 9). -/
theorem run (i x : ℕ) (hx : x < 2049) (s : List Bool)
    (meet : walk x s = z (i+s.length)) (k : ℕ) (hk : k ≤ 11) (hks : k ≤ s.length) :
    (emit (predict z) t i x s).drop (s.length-k) = segment t (i+(s.length-k)) k := by
  induction s generalizing i x with
  | nil => simp at hks; simp [hks,emit,segment]
  | cons b s ih =>
    by_cases he : (b::s).length = k
    · rw [short_run t z route i x hx _ meet (by omega),he,Nat.sub_self,List.drop_zero,Nat.add_zero]
    rw [walk,List.length_cons,show i+(s.length+1) = i+1+s.length by omega] at meet
    rw [List.length_cons] at he hks ⊢
    rw [emit, show s.length+1-k = (s.length-k)+1 by omega, List.drop_succ_cons,
      ih _ _ (Nat.mod_lt _ (by decide)) meet (by omega),
      show i+1+(s.length-k) = i+(s.length-k+1) by omega]

omit route in
theorem endpoint_cons (a : ℕ) (b : Bool) (s : List Bool) :
    endpoint 512 a (b :: s) = endpoint 512 (2*a+b.toNat) s := by
  unfold endpoint
  rw [List.length_cons,code,pow_succ]
  congr 1
  ring

/-- The same emitted stream works for all meeting times. Initial states in
the 512-state process may be chosen independently. -/
theorem meeting512 (i x : ℕ) (hx : x < 2049) (s : List Bool)
    (meet : walk x s = z (i+s.length)) (h : 9 ≤ s.length) (a c : ℕ) :
    endpoint 512 a (emit (predict z) t i x s) = endpoint 512 c (segment t i s.length) := by
  induction s generalizing i x a c with
  | nil => simp at h
  | cons b s ih =>
    by_cases hs : 9 ≤ s.length
    · rw [walk,List.length_cons,show i+(s.length+1) = i+1+s.length by omega] at meet
      rw [emit,List.length_cons,segment,endpoint_cons,endpoint_cons]
      exact ih _ _ (Nat.mod_lt _ (by decide)) meet hs _ _
    · rw [short_run t z route i x hx _ meet (by simp; omega)]
      exact forget _ _ _ (by rw [segment_length]; exact h)

#print axioms fixedEquiv
#print axioms run
#print axioms meeting512

end Coupling
