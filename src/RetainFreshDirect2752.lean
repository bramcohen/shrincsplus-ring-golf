import RetainPlan2752
import Mathlib.Tactic.Ring

namespace RetainPacked2752.FreshDirect
open AgeWords RetainBatch2752
set_option autoImplicit false
set_option exponentiation.threshold 2048
set_option maxHeartbeats 600000

abbrev R : Nat := 2^192

def G (a b : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => b * G a b n + a^n

theorem telescopes (a b n : Nat) (h : b < a) :
    (a-b)*G a b n+b^n = a^n := by
  induction n with
  | zero => simp [G]
  | succ n ih =>
    rw [G, Nat.pow_succ b, Nat.pow_succ a]
    calc
      _ = b*((a-b)*G a b n+b^n)+(a-b)*a^n := by ring
      _ = a^n*(b+(a-b)) := by rw [ih]; ring
      _ = _ := by rw [Nat.add_sub_of_le (Nat.le_of_lt h)]

def series (a b n : Nat) := if b < a then (a^n-b^n)/(a-b) else G a b n

theorem series_eq (a b n : Nat) : series a b n = G a b n := by
  rw [series]
  split
  next h =>
    have he := telescopes a b n h
    rw [← he, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by omega : 0 < a-b)]
  next => rfl

theorem slot_eq (q bits x y v : Nat) :
    slot q bits x y v = slot q bits x y 1 * v := by
  simp only [slot, Nat.shiftLeft_eq]
  ring

def step (a b d : Nat) (f : Nat → Nat → Nat) : Nat → Nat
  | 0 => f 0 0 % R
  | n+1 => b * step a b d f n +
      a^n * (a * (f (n+1) 0 % R) + d * (f (n+1) 1 % R))

theorem uniform (a b d c : Nat) (f : Nat → Nat → Nat) (n : Nat)
    (h : ∀ z t, f (z+1) t = c) :
    step a b d f n = b^n * (f 0 0 % R) + series a b n * (c % R) * (a+d) := by
  simp only [series_eq]
  induction n with
  | zero => simp [step, G]
  | succ n ih => rw [step, h n 0, h n 1, ih, G, Nat.pow_succ b]; ring

theorem drop (f : Nat → Nat → Nat) (z n : Nat) :
    store f z (n+1) / (2^384) = store f (z+1) n := by
  have hp : 0 < R := by decide
  rw [show (2:Nat)^384 = R * R by rfl, ← Nat.div_div_eq_div_mul, store,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.zero_add,
    Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.zero_add]

theorem sample_eq (f : Nat → Nat → Nat) (z n j t : Nat) (hj : j ≤ n) (ht : t ≤ 1) :
    sample (store f z (n+1)) j t = f (z+j) t % R := by
  induction j generalizing z n with
  | zero =>
    have hp : 0 < R := by decide
    have h : t = 0 ∨ t = 1 := by omega
    rcases h with rfl|rfl
    · simp [sample, store, Nat.add_mul_mod_self_left, R]
    · rw [sample, Nat.mul_zero, Nat.shiftRight_zero, Nat.mul_one, Nat.shiftRight_eq_div_pow,
        store, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp), Nat.zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.add_zero]
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [sample, Nat.mul_succ, Nat.add_comm (384*j), Nat.shiftRight_add,
        Nat.shiftRight_eq_div_pow _ 384, drop, show z+j.succ = z+1+j by omega]
      exact ih _ _ (by omega)

theorem step_eq (q bits unit extra n : Nat) (f : Nat → Nat → Nat) (j : Nat) (hj : j ≤ n) :
    foldAge q bits unit extra (store f 0 (n+1)) j =
      step (slot q bits unit unit 1) (slot q bits extra extra 1)
        (slot q bits (2*unit) unit 1) f j := by
  induction j with
  | zero => rw [foldAge, sample_eq f 0 n 0 0 hj (by decide), step]
  | succ j ih =>
    rw [foldAge, step]
    rw [sample_eq f 0 n _ 0 hj (by decide), sample_eq f 0 n _ 1 hj (by decide), Nat.zero_add,
      ih (by omega), slot_eq q bits extra extra,
      slot_eq q bits unit unit (f (j+1) 0 % R), slot_eq q bits (2*unit) unit (f (j+1) 1 % R)]

def entries (s : Config) (p : Nat) (w : State) (z t : Nat) :=
  mass s p {w with z := z, tz := t}

theorem commonTail (s : Config) (p : Nat) (w : State) (h : p = 0 ∨ 9 < w.k+w.x)
    (z t : Nat) : entries s p w (z+1) t = s.old p w.k := by
  cases p with
  | zero =>
    simp [entries, mass, WarmCore.Intake.Light.Setup.state, WarmCore.Intake.Light.root,
      WarmCore.Intake.Flow.start]
  | succ p =>
    have hx : 9 < w.k+w.x := h.resolve_left (by omega)
    simp [entries, mass, WarmCore.Intake.Light.Setup.state, WarmCore.Intake.Light.clip, hx]

def firstPart (s : Config) (p : Nat) (w : State) (a b d n : Nat) :=
  let f := entries s p w
  if p = 0 ∨ 9 < w.k+w.x then
    let c := s.old p w.k % R
    b^n * (f 0 0 % R) + pay c (series a b n * (a+d))
  else step a b d f n

theorem firstPart_eq (s : Config) (p : Nat) (w : State) (a b d n : Nat) :
    firstPart s p w a b d n = step a b d (entries s p w) n := by
  simp only [firstPart]
  split
  next h =>
    rw [uniform a b d _ _ n (commonTail s p w h)]
    unfold pay
    split
    next hz => simp [hz]
    next => ring
  next => rfl

def word (s : Config) (b : Nat) (w : State) :=
  let q := s.q
  let bits := slots q w
  let unit := 2*(den s.u b/4096)
  let extra := num s.u b
  let n := q-w.k-w.x-w.y
  let z := firstPart s (b-1) w (slot q bits unit unit 1) (slot q bits extra extra 1)
    (slot q bits (2*unit) unit 1) n
  let m := min w.y w.ty
  pay z (slot q bits 0 unit 1 ^ (w.y-m) * slot q bits 0 (2*unit) 1 ^ m)

theorem word_eq (s : Config) (b : Nat) (w : State) :
    word s b w = youngWord s.u b s.q (mass s (b-1)) w := by
  simp only [word, youngWord, packed, oldStore, firstPart_eq,
    step_eq _ _ _ _ _ _ _ (Nat.le_refl _), Nat.mul_assoc, pay]
  split
  next hz => exact (congrArg (fun x => x * _) hz).trans (Nat.zero_mul _) |>.symm
  next => rfl

def fresh (s : Config) (b : Nat) : Batch Entry :=
  concat (fun k => concat (fun x => concat (fun y => concat (fun a => concat (fun t =>
    let w : State := ⟨k,x,y,0,a,t,0⟩
    keep s.q w (word s b w))
    (min y 1+1)) (min x 1+1)) (s.q-k-x+1)) (s.q-k+1)) (s.q+1)

theorem fresh_eq (s : Config) (b : Nat) :
    fresh s b = youngList s.u b s.q (mass s (b-1)) := by
  simp only [fresh, word_eq, youngList]

end RetainPacked2752.FreshDirect
