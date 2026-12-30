import RetainOrdinaryGate2752

/-! The shift recurrences of RetainOrdinaryShift2752. -/
namespace RetainPacked2752.OrdinaryGate
set_option autoImplicit false
set_option maxHeartbeats 800000

def act (q bits i j x : ℕ) :=
  x + ((i*x) <<< bits) + ((j*x) <<< (bits*(q+1)))

theorem act_eq (q bits i j x : ℕ) :
    act q bits i j x = (1 + i*2^bits + j*(2^bits)^(q+1))*x := by
  rw [act, Nat.shiftLeft_eq, Nat.shiftLeft_eq, pow_mul]
  ring

def run (q bits i j x : ℕ) : ℕ → ℕ
  | 0 => x
  | n+1 => act q bits i j (run q bits i j x n)

theorem run_eq (q bits i j x n : ℕ) :
    run q bits i j x n = (1 + i*2^bits + j*(2^bits)^(q+1))^n*x := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [run, act_eq, ih, pow_succ' _ n, mul_assoc]

def scan (q bits s m : ℕ) (f : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, f 0)
  | n+1 =>
    let prev := scan q bits s m f n
    let p := act q bits (2*s) (2*s) prev.1
    (p, act q bits m m prev.2 + f (n+1) * p)

theorem scan_eq (q bits s m : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    scan q bits s m f n =
      (P s (2^bits) ((2^bits)^(q+1)) ^ n,
       horner (P s (2^bits) ((2^bits)^(q+1)))
         (1 + m*2^bits + m*(2^bits)^(q+1)) f n) := by
  induction n with
  | zero => simp [scan, horner]
  | succ n ih =>
    have hp : 1 + 2*s*2^bits + 2*s*(2^bits)^(q+1) =
        P s (2^bits) ((2^bits)^(q+1)) := by unfold P; ring
    simp only [scan, ih, act_eq, hp, horner, pow_succ' _ n]

def packedOld (q bits s m n : ℕ) (w : Weights) :=
  (scan q bits s m (a w) n).2 +
    (if n = 0 then 0 else (scan q bits s m (b w s) (n-1)).2 <<< bits) +
    (if n ≤ 1 then 0 else (scan q bits s m (c w s) (n-2)).2 <<< (bits*2))

theorem packedOld_eq (q bits s m n : ℕ) (w : Weights) :
    packedOld q bits s m n w =
      gathered w s (2^bits) ((2^bits)^(q+1)) (1 + m*2^bits + m*(2^bits)^(q+1)) n := by
  simp only [packedOld, gathered, scan_eq, Nat.shiftLeft_eq, pow_mul]
  split_ifs <;> ac_rfl

def applyYoung (v : State) (q bits s x : ℕ) :=
  let factor := fun c => run q bits (enter 2 0 (trim v 2 c) * s) (enter 2 2 (trim v 2 c) * s)
  let t := eraseThree v.ty
  let n := min t v.y
  let o := if t = 2 then 1 else 0
  factor 1 (factor 2 (factor 4 x o) (n-o)) (v.y-n)

theorem applyYoung_eq (v : State) (q bits s x : ℕ) :
    applyYoung v q bits s x = younger v s (2^bits) ((2^bits)^(q+1))*x := by
  simp only [applyYoung, run_eq, younger, palette, mul_assoc]

def shiftWord (v : State) (w : Weights) (u d q bits : ℕ) :=
  let s := den u d / 4096
  applyYoung v q bits s (packedOld q bits s (num u d) (openings v q) w)

theorem shiftWord_eq (v : State) (w : Weights) (u d q bits : ℕ) :
    shiftWord v w u d q bits = combined v w u d q (2^bits) ((2^bits)^(q+1)) := by
  simp only [shiftWord, applyYoung_eq, packedOld_eq, combined, spare]

end RetainPacked2752.OrdinaryGate
