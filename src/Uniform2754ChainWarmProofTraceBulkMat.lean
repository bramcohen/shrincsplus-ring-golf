import Uniform2754ChainWarmProofTraceBulkPack
namespace WarmCore.Intake.Light.Bulk
open Token
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option exponentiation.threshold 65536

inductive Mat where
  | stop
  | cell (offset coeff : Nat) (more : Mat)

def run (x : Nat) : Mat → Nat
  | .stop => 0
  | .cell j c t => Nat.add (Nat.mul (Nat.land (Nat.shiftRight x j) (2^256-1)) c) (run x t)

def join (f : Nat → Mat → Mat) : Nat → Mat → Mat
  | 0, tail => tail
  | n+1, tail => f n (join f n tail)

theorem run_join (x : Nat) (f : Nat → Mat → Mat) (g : Nat → Nat) (n b : Nat)
    (h : ∀ j, j < n → ∀ t, run x (f j t) = g j*b + run x t) (t : Mat) :
    run x (join f n t) = accumulate g n*b + run x t := by
  induction n with
  | zero => simp [join,accumulate]
  | succ n ih =>
    rw [join,h n (by omega),ih (fun j hj => h j (by omega)),accumulate,Nat.add_mul]
    omega

def insert (A : Sheet) (l g G n t h : Nat) (tail : Mat) :=
  if 1 < G+h then tail else
    let c := comb (G+h) h * 4^h * (comb (g+t-(G+h)) (t-h) * 2^(t-h))
    .cell (256*address (l-t) (l-n) (G+h)) (c*A n t) tail

def make (A : Sheet) (l g G : Nat) : Mat :=
  join (fun n => join (fun t => join (insert A l g G n t) (min t 1+1)) (n+1)) (l+1) .stop

theorem run_make (stage : Nat) (A : Sheet) (V : Samples) (l i g F G : Nat) (hl : l ≤ 9)
    (hv : SparseAt stage V) (ok : small stage V (l+g) i F = true) :
    run (diagonal stage V (l+g) i F) (make A l g G) = dot l (entries V l i g F G) A := by
  let x := diagonal stage V (l+g) i F
  unfold make dot
  rw [run_join x _ (fun n => accumulate (fun t => entries V l i g F G n t * A n t) (n+1))
    _ 1 _ .stop,run,Nat.mul_one,Nat.add_zero]
  intro n hn tail
  rw [run_join x _ (fun t => entries V l i g F G n t * A n t) _ 1 _ tail,Nat.mul_one]
  intro t ht rest
  rw [run_join x _ (feed V l i g F G n t) _ (A n t) _ rest,entries,Nat.mul_one]
  intro h _ ys
  unfold insert feed
  split
  · simp
  next e =>
    change get x (address (l-t) (l-n) (G+h)) * _ + run x ys = _
    rw [diagonal_get stage V l i g F G n t h hl (by omega) (by omega) (by omega)]
    · rw [←Nat.mul_assoc,Nat.mul_comm (V _ _ _ _ _ _)]
    · exact hv
    exact ok

def total : Mat → Nat
  | .stop => 0
  | .cell _ c t => c + total t

theorem run_le (x : Nat) (m : Mat) : run x m ≤ width * total m := by
  induction m with
  | stop => simp [total,run]
  | cell j c t ih =>
    rw [total,Nat.mul_add]
    apply Nat.add_le_add _ ih
    apply Nat.mul_le_mul_right
    change (x >>> j) &&& (2^256-1) ≤ 2^256
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.le_of_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

def atIndex {α : Type} (n : Nat) (f : Nat → α) :=
  match n with
  | 0 => f 0
  | k+1 => f (k+1)

theorem atIndex_eq {α : Type} (n : Nat) (f : Nat → α) : atIndex n f = f n := by
  cases n <;> rfl

def matrix (A : Cube) (l g G : Nat) :=
  atIndex l fun l => atIndex g fun g => atIndex G fun G => make (A l) l g G

theorem matrix_eq (A : Cube) (l g G : Nat) : matrix A l g G = make (A l) l g G := by
  simp only [matrix,atIndex_eq]

/-- Consume ten multiply-adds per recursion, leaving the shorter tail to run. -/
inductive Batch where
  | last (m : Mat)
  | ten (j0 c0 j1 c1 j2 c2 j3 c3 j4 c4 j5 c5 j6 c6 j7 c7 j8 c8 j9 c9 : Nat) (rest : Batch)

def batch : Mat → Batch
  | (.cell j0 c0 (.cell j1 c1 (.cell j2 c2 (.cell j3 c3 (.cell j4 c4 (.cell j5 c5 (.cell j6 c6 (.cell j7 c7 (.cell j8 c8 (.cell j9 c9 m)))))))))) => .ten j0 c0 j1 c1 j2 c2 j3 c3 j4 c4 j5 c5 j6 c6 j7 c7 j8 c8 j9 c9 (batch m)
  | m => .last m

def evalBatch (x : Nat) : Batch → Nat
  | .last m => run x m
  | .ten j0 c0 j1 c1 j2 c2 j3 c3 j4 c4 j5 c5 j6 c6 j7 c7 j8 c8 j9 c9 rest =>
    Nat.add (Nat.mul (Nat.land (Nat.shiftRight x j0) (2^256-1)) c0) (
    Nat.add (Nat.mul (Nat.land (Nat.shiftRight x j1) (2^256-1)) c1) (
    Nat.add (Nat.mul (Nat.land (Nat.shiftRight x j2) (2^256-1)) c2) (
    Nat.add (Nat.mul (Nat.land (Nat.shiftRight x j3) (2^256-1)) c3) (
    Nat.add (Nat.mul (Nat.land (Nat.shiftRight x j4) (2^256-1)) c4) (
    Nat.add (Nat.mul (Nat.land (Nat.shiftRight x j5) (2^256-1)) c5) (
    Nat.add (Nat.mul (Nat.land (Nat.shiftRight x j6) (2^256-1)) c6) (
    Nat.add (Nat.mul (Nat.land (Nat.shiftRight x j7) (2^256-1)) c7) (
    Nat.add (Nat.mul (Nat.land (Nat.shiftRight x j8) (2^256-1)) c8) (
    Nat.add (Nat.mul (Nat.land (Nat.shiftRight x j9) (2^256-1)) c9) (
    evalBatch x rest))))))))))

theorem batch_eq (x : Nat) (m : Mat) : evalBatch x (batch m) = run x m := by
  induction m using batch.induct with
  | case1 =>
    rename_i ih
    rw [batch,evalBatch,ih]
    rfl
  | case2 =>
    rw [batch]
    · rfl
    assumption

def quote (stage : Nat) (V : Samples) (A : Cube) (l i g F G : Nat) :=
  evalBatch (diagonal stage V (l+g) i F) (batch (matrix A l g G))

theorem quote_eq (stage : Nat) (V : Samples) (A : Cube) (l i g F G : Nat) (hl : l ≤ 9)
    (hv : SparseAt stage V) (ok : small stage V (l+g) i F = true) :
    quote stage V A l i g F G = dot l (entries V l i g F G) (A l) := by
  rw [quote,batch_eq,matrix_eq,run_make stage _ _ _ _ _ _ _ hl hv ok]

def safe (A : Cube) (l g G : Nat) := decide (width * total (matrix A l g G) + 2^500 ≤ large)

theorem enough (stage : Nat) (V : Samples) (A : Cube) (l i g F G : Nat) (hl : l ≤ 9)
    (hv : SparseAt stage V) (ok : small stage V (l+g) i F = true) (bound : safe A l g G = true) :
    dot l (entries V l i g F G) (A l) + 2^500 ≤ large := by
  rw [←quote_eq stage V A l i g F G hl hv ok]
  rw [quote,batch_eq]
  exact Nat.le_trans (Nat.add_le_add_right (run_le _ _) _) (of_decide_eq_true bound)

#print axioms quote_eq
#print axioms enough
end WarmCore.Intake.Light.Bulk
