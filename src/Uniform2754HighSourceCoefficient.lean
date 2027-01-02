import Uniform2754HighSourceShiftMoment
import Mathlib.Tactic.Ring
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
set_option maxHeartbeats 12000000
set_option maxRecDepth 18000
section
structure Offer where
  wait : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  deriving DecidableEq

def chooseOrdered : List Offer → ℕ → ℕ → ℕ → ℕ
  | [],_,_,_ => 1
  | z::zs,b,c,d =>
    z.wait * chooseOrdered zs b c d +
    z.b * b * chooseOrdered zs (b-1) c d +
    z.c * c * chooseOrdered zs b (c-1) d +
    z.d * d * chooseOrdered zs b c (d-1)

abbrev Row := ℕ → ℕ → ℕ → ℕ
def polynomial : List Offer → Row → ℕ
  | [],r => r 0 0 0
  | z::zs,r =>
    z.wait * polynomial zs r +
    z.b * polynomial zs (fun i j l => r (i+1) j l) +
    z.c * polynomial zs (fun i j l => r i (j+1) l) +
    z.d * polynomial zs (fun i j l => r i j (l+1))

def falling (b c d : ℕ) : Row := fun i j l =>
  b.descFactorial i * c.descFactorial j * d.descFactorial l

theorem shift (b i : ℕ) :
    b.descFactorial (i+1) = b * (b-1).descFactorial i := by
  cases b with
  | zero => simp
  | succ b => rw [Nat.succ_descFactorial_succ,Nat.succ_sub_one]

theorem linear (zs : List Offer) (x : ℕ) (r : Row) :
    polynomial zs (fun i j l => x * r i j l) = x * polynomial zs r := by
  induction zs generalizing r with
  | nil => rfl
  | cons z zs ih =>
    simp only [polynomial,ih]
    ring

theorem ordered (zs : List Offer) (b c d : ℕ) :
    polynomial zs (falling b c d) = chooseOrdered zs b c d := by
  induction zs generalizing b c d with
  | nil => simp [chooseOrdered,polynomial,falling]
  | cons z zs ih =>
    have B : (fun i j l => falling b c d (i+1) j l) =
        (fun i j l => b * falling (b-1) c d i j l) := by
      funext i j l
      unfold falling
      rw [shift]
      ring
    have C : (fun i j l => falling b c d i (j+1) l) =
        (fun i j l => c * falling b (c-1) d i j l) := by
      funext i j l
      unfold falling
      rw [shift]
      ring
    have D : (fun i j l => falling b c d i j (l+1)) =
        (fun i j l => d * falling b c (d-1) i j l) := by
      funext i j l
      unfold falling
      rw [shift]
      ring
    rw [polynomial,B,C,D,linear,linear,linear,chooseOrdered,ih,ih,ih,ih]
    ring
#print axioms ordered
end

def rate (lag index site window : ℕ) :=
  let first := if index=0 then 9 else 10
  let age := site + (if index=2 then 1 else 0)
  2^(11-min 11 (max first (lag+window) - age))

def fee (lag index site : ℕ) : Offer :=
  ⟨2048,rate lag index site 4,rate lag index site 8,rate lag index site 12⟩

def triplePoly (lag r : ℕ) (row : Row) :=
  let p := fun a b => polynomial [fee lag 0 a,fee lag 1 1,fee lag 2 b] row
  p 1 1 + if r=0 then p 0 1 + p 1 0 else 0

def terms : List (ℕ × ℕ × ℕ) :=
  (List.range 4).flatMap fun i =>
    (List.range (4-i)).flatMap fun j =>
      (List.range (4-i-j)).map fun l => (i,j,l)

def coeff (lag r : ℕ) :=
  terms.map fun z => triplePoly lag r (fun i j l => if z=(i,j,l) then 1 else 0)

def archive : List (List ℕ) := [[25769803776, 46137344, 26624, 5, 218103808, 253952, 72, 589824, 336, 512, 218103808, 253952, 72, 1179648, 672, 1536, 589824, 336, 1536, 512], [8589934592, 16777216, 10240, 2, 83886080, 106496, 32, 262144, 160, 256, 83886080, 106496, 32, 524288, 320, 768, 262144, 160, 768, 256], [25769803776, 37748736, 18432, 3, 218103808, 212992, 52, 589824, 288, 512, 218103808, 212992, 52, 1179648, 576, 1536, 589824, 288, 1536, 512], [8589934592, 12582912, 6144, 1, 83886080, 81920, 20, 262144, 128, 256, 83886080, 81920, 20, 524288, 256, 768, 262144, 128, 768, 256], [25769803776, 37748736, 18432, 3, 176160768, 172032, 42, 376832, 184, 256, 218103808, 212992, 52, 966656, 472, 1024, 589824, 288, 1280, 512], [8589934592, 12582912, 6144, 1, 67108864, 65536, 16, 163840, 80, 128, 83886080, 81920, 20, 425984, 208, 512, 262144, 128, 640, 256], [25769803776, 37748736, 18432, 3, 88080384, 86016, 21, 94208, 46, 32, 218103808, 212992, 52, 483328, 236, 256, 589824, 288, 640, 512], [8589934592, 12582912, 6144, 1, 33554432, 32768, 8, 40960, 20, 16, 83886080, 81920, 20, 212992, 104, 128, 262144, 128, 320, 256]]

theorem exactTable :
    ((List.range 4).flatMap fun lag => (List.range 2).map (coeff lag)) = archive := by
  decide +kernel
#print axioms exactTable
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Joint
