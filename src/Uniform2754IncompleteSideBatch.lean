import Uniform2754IncompleteSidePackedPrice
import Uniform2754IncompleteSideEligibility
import Uniform2754IncompleteSideDecode
import Uniform2754IncompleteSideRootBound

namespace Uniform2754.SideEval.Wide

structure Batch where
  last : ℕ
  L : ℕ
  h : ℕ
  p : ℕ
  w : ℕ
  work : ℕ
  shift : ℕ
  bits : ℕ
  t : ℕ
  top : ℕ
  cap : ℕ → ℕ
  age : ℕ → ℕ

namespace Batch
variable (b : Batch)

def n := b.last+1
def size := b.n*b.t
def scale := 2^b.bits
def seed := b.scale * ones b.w b.t
def fits (e z : ℕ) := guard b.w ((b.n-e)*b.t) b.work z

def stack (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => stack j k +
      (rates (b.t*b.w) b.n b.L b.h (b.cap k) j <<< (k*b.w))

def low (j : ℕ) := j+1-b.h

def weighted (v j : ℕ) :=
  product b.w b.size b.work (b.stack j b.t) v (b.low j) (j+b.top-b.low j)

def keep (k j : ℕ) := decide (b.age k ≤ max 1 j)

def allow (v j : ℕ) :=
  if j < 3 then v &&& laneMask b.w b.t b.n (fun k => b.keep k j) else v

def cost (e v : ℕ) :=
  let j := (decode e).1
  let x := (decode e).2
  b.allow (combine b.w ((b.n-e)*b.t) b.work b.shift j x b.p v (b.weighted v j)) j

structure Grid : Prop where
  last : b.last < 2048
  size : b.L*2^b.h ≤ 2048
  p : 0 < b.p
  price : b.p ≤ 12
  lanes : 0 < b.t
  top : 1 ≤ b.top
  bits : b.top ≤ 5
  cap : ∀ k < b.t, b.cap k ≤ 28
  width : ∀ k < b.t, b.cap k < 2^b.top
  shift : 15 ≤ b.shift
  scale : b.bits < b.work
  work : b.work+10+b.shift ≤ b.w

def lane (k m gap y : ℕ) : Lane where
  w := b.w
  t := b.t
  k := k
  last := b.last
  stop := y
  gap := gap
  scale := b.scale
  seed := b.seed
  B := 2^(b.work+10)
  U := 2^b.work
  cost := b.cost
  fits := b.fits
  f := fee m b.L b.h (b.cap k) b.p y

variable {b}
theorem Grid.room (g : b.Grid) : 17 ≤ b.w := by
  have := g.shift
  have := g.work
  omega

theorem stackEq (g : b.Grid) (j x : ℕ) (hj : j ≤ 10) :
    b.stack j b.t = vec b.w b.size (units b.L j x b.h b.t b.cap) := by
  have hw : 17 ≤ b.t*b.w := g.room.trans (by simpa using Nat.mul_le_mul_right b.w (show 1 ≤ b.t from g.lanes))
  have hn : b.n ≤ 2048 := g.last
  rw [size,←lanePrices g.lanes hw hn hj g.size x _ g.cap]
  suffices h : ∀ t, b.stack j t = ∑ k ∈ Finset.range t,
      (rates (b.t*b.w) b.n b.L b.h (b.cap k) j <<< (k*b.w)) from h _
  intro t
  induction t with
  | zero => simp [stack]
  | succ t ih => rw [stack,Finset.sum_range_succ,ih]

#print axioms stackEq
end Batch
end Uniform2754.SideEval.Wide
