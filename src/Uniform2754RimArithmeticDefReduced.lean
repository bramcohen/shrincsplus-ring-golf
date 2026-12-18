import Uniform2754RimArithmeticDefFast

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
set_option maxHeartbeats 2000000

def width (n : ℕ) := 11 + 19*n

theorem mass_lt (p : Pattern) (n c f : ℕ) (hp : p.length = 4) (hc : c+f ≤ n) :
    (poolPoly p c f words).eval 1 < 2^width n := by
  rw [poolPoly_eval]
  simp only [packedRanks,mul_one]
  apply lt_of_le_of_lt (weighted_bound _ ((2^19)^(c+f)) _)
  · refine lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by decide : 0 < 2^19) hc)) ?_
    rw [width,pow_add,pow_mul]
    exact Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
  intro v
  rw [mul_assoc,pow_add]
  have e := atom_bound p v.1 hp
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left e.1 c)
    (Nat.pow_le_pow_left e.2 f))

/-- Multiply by a+b·2^l repeatedly, so adjacent degrees share the previous term. -/
def raised (a b l v n : ℕ) : ℕ :=
  Nat.rec v (fun _ e => Nat.add (Nat.mul e a) (Nat.shiftLeft (Nat.mul e b) l)) n

theorem raised_eq (a b l v n : ℕ) : raised a b l v n = v*(a+b*2^l)^n := by
  induction n with
  | zero => simp [raised]
  | succ n ih =>
    change raised a b l v n * a + ((raised a b l v n * b) <<< l) = _
    rw [ih,Nat.shiftLeft_eq,pow_succ]
    ring

def fold (l c f : ℕ) : List RankAtom → ℕ :=
  List.rec (motive := fun _ => ℕ) 0 (fun z _ r =>
    Nat.add (raised z.1 z.2.1 l (raised z.2.2.1 z.2.2.2.1 l z.2.2.2.2 f) c) r)

theorem fold_eq (L : List RankAtom) (l c f : ℕ) :
    fold l c f L = readRanks L c f (2^l) := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    rcases z with ⟨a,b,x,y,w⟩
    change raised a b l (raised x y l w f) c + fold l c f L = _
    rw [raised_eq, raised_eq, ih]
    simp only [readRanks,List.map_cons,List.sum_cons]
    ring

/-- Canonicalize both exponents before the shared computation. -/
def eval (L : List RankAtom) (n c f : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun i _ =>
    Nat.rec (motive := fun _ => ℕ) 0 (fun j _ => fold (width n) i j L) (f+1)) (c+1)

theorem eval_eq (L : List RankAtom) (n c f : ℕ) :
    eval L n c f = readRanks L c f (2^width n) :=
  fold_eq L (width n) c f

theorem kernel_eq (p : Pattern) (L : List RankAtom) (n c f i : ℕ)
    (hp : p.length = 4) (hL : L = fastRanks p) (hc : c+f ≤ n) :
    kernel p c f i = 32400^(78-c-f) *
      (eval L n c f / (2^width n)^i % (2^width n)) := by
  rw [eval_eq,hL,readRanks_eq,←poolPoly_eval,
    packed_digit _ _ _ (mass_lt p n c f hp hc),poolPoly_coeff,kernel]

#print axioms kernel_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced
