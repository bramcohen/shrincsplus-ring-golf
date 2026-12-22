import Uniform2754LateWeightedFrame

/-! Input format for one date. Each 68-bit field contains the mantissa
and shift of the exact numerator over 2^160, followed by the vertex. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted

namespace Fast

structure Recipe where
  excess : ℕ
  tail : ℕ
  data : ℕ

def Factors.ofNum (u h z : ℕ) : Factors :=
  ⟨(F.ofN u).divN 4096,(F.ofN h).divN 4096,(F.ofN z).divN 4096⟩

def Table.last : Table := ⟨F.ofN 1,fun _ _ _ _ => F.ofN 1⟩

def Table.phi (D : Table) (r : Row) (t : ℕ) := if t < r.start then D.L else F.ofN 1

def Table.avg (D : Table) (a : F) (p f : Bool) : ℕ → ℕ → F
  | 0,c => D.V c p 0 f
  | n+1,c => ((a.times (D.avg a p f n c)).plus (D.avg a p f n (c+1))).divN 2

def allowed (_r : Row) (t k : ℕ) (p : Bool) :=
  if !p && 0 < k && k ≤ 3 then t%4 else 0

def flagLimit (r : Row) (t : ℕ) :=
  if r.start < t && t%4 != 0 then [false,true] else [false]

namespace Recipe
variable (P : Recipe)

def step := (F.ofN P.excess).divN 65536
def ratio := (F.ofN P.tail).divN 65536

def index (k : ℕ) (p : Bool) (d : ℕ) (f : Bool) :=
  21*f.toNat + (if d = 0 then k*2+p.toNat else 12+(k-1)*3+(d-1))

def field (k : ℕ) (p : Bool) (d : ℕ) (f : Bool) :=
  (P.data >>> (68*index k p d f)) % 2^68

def cell (k : ℕ) (p : Bool) (d : ℕ) (f : Bool) :=
  let field := P.field k p d f
  (F.ofN ((field % 2^53) <<< ((field >>> 53) % 256))).divN (2^160)

def vertex (k : ℕ) (p : Bool) (d : ℕ) (f : Bool) := P.field k p d f >>> 61

def grid (A : Factors) (r : Row) (t : ℕ) (D : Table) : Table :=
  ⟨D.L.times ((F.ofN 1).plus P.step),fun k p d f =>
    let fee := if t = r.start then A.U.power (k+2*p.toNat) else F.ofN 1
    fee.times ((P.ratio.power (k-5)).times (P.cell (min k 5) p d f))⟩

def nextRatio (A : Factors) (r : Row) (t : ℕ) :=
  if t = r.start then A.U.times P.ratio else P.ratio

def shift (r : Row) (t : ℕ) (D : Table) :=
  ((F.ofN 2).times P.ratio).minus (D.phi r t)

def checkGrowth (r : Row) (t : ℕ) (D : Table) (prev : F) :=
  let z := P.shift r t D
  prev.le z && [false,true].all fun p => [false,true].all fun f =>
    (List.range 5).all fun c =>
      let T := D.avg (D.phi r t) p f 5
      (T (c+1)).le (z.times (T c))

def checkCell (A : Factors) (r : Row) (t : ℕ) (D : Table)
    (k : ℕ) (p : Bool) (d : ℕ) (f : Bool) :=
  let B : Frame := ⟨A,r,t,D,k,p,d,f⟩
  let y := r.lanes-(k+2*p.toNat)
  ((B.full y).reserve (P.cell k p d f) P.step).check y (P.vertex k p d f)

def check (A : Factors) (r : Row) (t : ℕ) (D : Table) (prev : F) :=
  P.checkGrowth r t D prev && (List.range 6).all fun k => [false,true].all fun p =>
    (List.range (allowed r t k p+1)).all fun d => (flagLimit r t).all fun f =>
      P.checkCell A r t D k p d f

end Recipe
end Fast
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
