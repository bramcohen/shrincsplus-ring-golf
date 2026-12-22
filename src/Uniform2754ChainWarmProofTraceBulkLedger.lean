import Uniform2754ChainWarmProofTraceBulkDebt
import Uniform2754ChainWarmProofTraceStreamDebt
namespace WarmCore.Intake.Light.Bulk
open Token WarmCore.Intake.Light.Stream
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000
set_option exponentiation.threshold 65536

abbrev Book := Nat → Nat → Nat × Nat

def tierOK (V : Cube) (T : Book) (d : Nat) :=
  (List.range (min (d+1) 26)).all fun n =>
    decide (T d n = (table large V (d-n) n,table 1 V (d-n) n))

def Ready (V : Cube) (T : Book) := (List.range 29).all (tierOK V T) = true

def lookup (V : Cube) (T : Book) (R l n : Nat) :=
  if l+n ≤ 28 ∧ n < 26 then
    if R = 1 then (T (l+n) n).2 else (T (l+n) n).1
  else table R V l n

theorem lookup_eq {V : Cube} {T : Book} (ok : Ready V T) (R : Nat) (h : R = 1 ∨ R = large) :
    lookup V T R = table R V := by
  funext l n
  unfold lookup
  split
  next hb =>
    have a := List.all_eq_true.mp ok (l+n) (List.mem_range.mpr (by omega))
    have b := of_decide_eq_true (List.all_eq_true.mp a n (List.mem_range.mpr (by omega)))
    rw [Nat.add_sub_cancel] at b
    rw [b]
    rcases h with rfl | rfl
    · rfl
    rw [if_neg (by decide +kernel : large ≠ 1)]
  rfl

def cachedRows (V : Cube) (T : Book) (R q low : Nat) (w : Nat → Nat) :=
  addN (fun l => w l * (Flow.atNat l fun l =>
    addN (fun h => addN (fun y =>
      if h+y < 26 ∧ low ≤ l+(h+y) then share (q-l) h y * lookup V T R l (h+y)
      else 0) (q-l-min (q-l) 2+1)) (min (q-l) 2+1))) (q+1)

theorem rows_eq {V : Cube} {T : Book} (ok : Ready V T) (R : Nat) (h : R = 1 ∨ R = large)
    (q low : Nat) (w : Nat → Nat) :
    cachedRows V T R q low w = applyRows R q V low w := by
  unfold cachedRows
  rw [lookup_eq ok R h]
  rfl

def checks (s : Setup) (n : Nat) (T : Book) (debt : Nat → Nat) (fine : List Nat) :=
  let v := s.stage n
  decide (cachedRows v T 1 s.q 0 debt < large ∧
    cachedRows v T 1 s.q 10 (fun i => fine.getD i 0) < large)

def bill (s : Setup) (n : Nat) (T : Book) (debt : Nat → Nat) (fine closed : List Nat) (j : Nat) :=
  let v := s.stage n
  closed.getD j 0 +
    (up (Bits.part 1024 (cachedRows v T large s.q 0 debt) j) (2^500) 1 +
     up (if s.q ≤ 9 then 0 else
       Bits.part 1024 (cachedRows v T large s.q 10 (fun i => fine.getD i 0)) j) (2^500) 1)

theorem agree (f g : Nat → Nat) (q : Nat) (h : ∀ i, i ≤ q → f i = g i)
    (R low : Nat) (V : Cube) :
    applyRows R q V low f = applyRows R q V low g := by
  suffices z : ∀ k, k ≤ q+1 →
      addN (fun l => f l * row R q V low l) k = addN (fun l => g l * row R q V low l) k from
    z _ (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih => rw [addN,addN,ih (by omega),h k (by omega)]

theorem bills {s : Setup} {n : Nat} {T : Book} {debt : Nat → Nat} {fine closed : List Nat}
    (ok : Ready (s.stage n) T) (bound : checks s n T debt fine = true)
    (w : Occupancy) (r : Bank) :
    (List.range (s.q+1)).map (pin s n w r debt fine closed) =
    (List.range (s.q+1)).map (bill s n T debt fine closed) := by
  let f := cache (gross (eligible w) s.q) s.q fine
  have a (R : Nat) := agree (fun i => fine.getD i 0) f s.q
    (fun i hi => by simp only [f,cache,if_pos hi]) R 10 (s.stage n)
  simp only [checks,rows_eq ok 1 (.inl rfl),decide_eq_true_eq,a] at bound
  apply List.map_congr_left
  intro j hj
  have hj' : j ≤ s.q := Nat.le_of_lt_succ (List.mem_range.mp hj)
  simp only [bill,rows_eq ok large (.inr rfl),a]
  rw [projection_eq _ _ _ _ (show fits _ _ _ _ = true from decide_eq_true bound.1),
    spill_eq _ _ _ _ (show fits _ _ _ _ = true from decide_eq_true bound.2)]
  unfold pin
  rw [cache,if_pos hj']

#print axioms bills
end WarmCore.Intake.Light.Bulk
