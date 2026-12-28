import LateDirectLanes

namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.LateLanes.Double
open Finset
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 3600000

abbrev Grid := ℕ → ℕ → ℕ

def row (b : ℕ) (t : Tick) (F : Grid) (a x : ℕ) :=
  t.idle * F a x + t.fresh * F a (x+1) + t.joins * F (a+1) x + t.select * F a (x+b)

def cells (b : ℕ) (G : Grid) (L : List Tick) := L.foldr (row b) G

def push (R b : ℕ) (t : Tick) (F : ℕ → ℕ) (a : ℕ) :=
  t.idle * F a + t.fresh * (F a / R) + t.joins * F (a+1) + t.select * (F a / R^b)

def packed (R b m : ℕ) (G : Grid) (L : List Tick) :=
  L.foldr (push R b) (fun a => _root_.Alias29.Radix.encode R (m+1) (G a))

variable {n b R m A B : ℕ} {T : Levels} {M : Finset ℕ} {L : List Tick} {G : Grid}

theorem decode (base : ∀ a r d, a+r+d ≤ n →
    G a (d*(n+1)+r) = (if d ∈ M then T d a r else 0))
    (a r d : ℕ) (h : a+r+d+L.length ≤ n) :
    cells (n+1) G L a (d*(n+1)+r) = lane T M L a r d := by
  induction L generalizing a r d with
  | nil => exact (base a r d (by simpa using h)).trans (LateLanes.nil T M a r d).symm
  | cons t L ih =>
    rw [List.length_cons] at h
    change row (n+1) t (cells (n+1) G L) a _ = _
    rw [row,LateLanes.cons,ih a r d (by omega), Nat.add_assoc (d*(n+1)) r 1,
      ih a (r+1) d (by omega), ih (a+1) r d (by omega),
      show d*(n+1)+r+(n+1) = (d+1)*(n+1)+r by ring, ih a r (d+1) (by omega)]

theorem stop (hi : ∀ a x, m < x → G a x = 0) (a x : ℕ) (hx : m < x) :
    cells b G L a x = 0 := by
  induction L generalizing a x with
  | nil => exact hi a x hx
  | cons t L ih =>
    change row b t (cells b G L) a x = 0
    rw [row, ih a x hx, ih a (x+1) (by omega), ih (a+1) x hx, ih a (x+b) (by omega)]
    simp

theorem cap (base : ∀ a x, G a x ≤ A)
    (size : ∀ t ∈ L, t.idle+t.fresh+t.joins+t.select ≤ B) (a x : ℕ) :
    cells b G L a x ≤ A * B^L.length := by
  induction L generalizing a x with
  | nil => simpa [cells] using base a x
  | cons t L ih =>
    have p := size t (by simp)
    have q := ih (fun t ht => size t (List.mem_cons_of_mem _ ht))
    change row b t (cells b G L) a x ≤ _
    rw [row,List.length_cons,pow_succ,← mul_assoc,mul_comm (A * B^L.length)]
    refine le_trans ?_ (Nat.mul_le_mul_right _ p)
    simp only [add_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (q _ _)) (Nat.mul_le_mul_left _ (q _ _)))
      (Nat.mul_le_mul_left _ (q _ _))) (Nat.mul_le_mul_left _ (q _ _))

theorem drop (f : ℕ → ℕ) (small : ∀ x, f x < R) (hi : ∀ x, m < x → f x = 0) (q : ℕ) :
    _root_.Alias29.Radix.encode R (m+1) f / R^q =
      _root_.Alias29.Radix.encode R (m+1) (fun x => f (x+q)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, ← Nat.div_div_eq_div_mul, ih, LateLanes.shift _ (small (0+q))
      (hi (m+1+q) (by omega))]
    simp only [Nat.add_assoc, Nat.add_comm 1 q]

theorem run_eq (base : ∀ a x, G a x ≤ A) (hi : ∀ a x, m < x → G a x = 0)
    (size : ∀ t ∈ L, t.idle+t.fresh+t.joins+t.select ≤ B)
    (hb : 1 ≤ B) (room : A * B^L.length < R) (a : ℕ) :
    packed R b m G L a = _root_.Alias29.Radix.encode R (m+1) (cells b G L a) := by
  induction L generalizing a with
  | nil => rfl
  | cons t L ih =>
    have cost := fun u hu => size u (List.mem_cons_of_mem t hu)
    have free : A * B^L.length < R := lt_of_le_of_lt
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_right hb (Nat.le_succ L.length))) room
    have ok := ih cost free
    have cut := drop (cells b G L a) (fun x => (cap base cost a x).trans_lt free) (stop hi a)
    change push R b t (packed R b m G L) a =
      _root_.Alias29.Radix.encode R (m+1) (row b t (cells b G L) a)
    have one := cut 1
    rw [pow_one] at one
    rw [push,ok,ok,one,cut b]
    simp only [_root_.Alias29.Radix.encode,row,add_mul,sum_add_distrib,mul_sum,mul_assoc]

theorem read (seed : ∀ a r d, a+r+d ≤ n →
    G a (d*(n+1)+r) = (if d ∈ M then T d a r else 0))
    (base : ∀ a x, G a x ≤ A) (hi : ∀ a x, m < x → G a x = 0)
    (size : ∀ t ∈ L, t.idle+t.fresh+t.joins+t.select ≤ B) (hl : L.length ≤ n)
    (hb : 1 ≤ B) (room : A * B^L.length < R) :
    packed R (n+1) m G L 0 % R = ∑ j ∈ M, tickRun (T j) L j 0 0 := by
  rw [run_eq base hi size hb room]
  have hp : 0 < R := Nat.zero_le _ |>.trans_lt room
  have h := _root_.Alias29.Radix.extract R hp (m+1) (cells (n+1) G L 0)
    (fun i _ => (cap base size 0 i).trans_lt room) 0 (Nat.succ_pos _)
  have g := decode seed 0 0 0 (by simpa using hl : 0+0+0+L.length ≤ n)
  simpa [_root_.Alias29.Radix.unpack,lane] using h.trans (by simpa using g :
    cells (n+1) G L 0 0 = lane T M L 0 0 0)

end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered.Census.LateLanes.Double
