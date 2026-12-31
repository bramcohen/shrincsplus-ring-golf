import Uniform2754HighSourceRollingHomogeneous
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Signed
noncomputable section
set_option maxHeartbeats 2600000

def get : List ℕ → ℕ → ℕ
  | [],_ => 0
  | x::_,0 => x
  | _::xs,n+1 => get xs n

def pulse : List ℕ → List ℕ
  | [] => []
  | x::xs => (x+get xs 0)::pulse xs

theorem pulseEq (x : List ℕ) (i : ℕ) :
    get (pulse x) i=get x i+get x (i+1) := by
  induction x generalizing i with
  | nil => simp [get,pulse]
  | cons y ys ih =>
    cases i
    · rfl
    · simp only [pulse,get,ih]

def curve : ℕ → List ℕ → List ℕ
  | 0,_ => []
  | n+1,x => get x 0 :: curve n (pulse x)

def lift (x : List ℕ) (i : ℕ) : ℚ := (get x i : ℚ)*256^i/2^128
def perRole (x : List ℕ) (i : ℕ) := lift x i/i.factorial
def radius : ℚ := 1/256

theorem liftPulse (x : List ℕ) : lift (pulse x)=mix [(1,radius)] (lift x) := by
  funext i
  simp only [lift,pulseEq,Nat.cast_add,pow_succ,mix,radius]
  ring

theorem curveEq (x : List ℕ) {i n : ℕ} (a : i<n) :
    (get (curve n x) i : ℚ)/2^128=charge radius (lift x) i := by
  induction i generalizing x n with
  | zero =>
    cases n
    · omega
    simp only [curve,get,charge,List.replicate_zero,mix,lift,pow_zero,mul_one]
  | succ i ih =>
    cases n
    · omega
    rw [curve,get,ih _ (by omega)]
    unfold charge
    rw [liftPulse,nest,lastFirst,List.replicate_succ]

theorem curveBound (x : List ℕ) {f : ℕ → ℚ} {i n : ℕ} (a : i<n)
    (v : atRate radius f i ≤ (get (curve n x) i:ℚ)/2^128) :
    atRate radius f i ≤ charge radius (fun j => j.factorial * perRole x j) i := by
  have e : (fun j => j.factorial * perRole x j)=lift x := by
    funext j
    have p : (j.factorial:ℚ)≠0 := by positivity
    unfold perRole
    field_simp
  rw [e,←curveEq x a]
  exact v
#print axioms curveBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling
