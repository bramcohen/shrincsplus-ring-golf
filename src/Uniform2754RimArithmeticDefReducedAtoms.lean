import Uniform2754RimArithmeticDefReduced
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced.ClosedBanks
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

structure Basis where
  a : ℕ
  b : ℕ
  w : ℕ
  s0 : ℕ
  x0 : ℕ
  y0 : ℕ
  s1 : ℕ
  x1 : ℕ
  y1 : ℕ
  s2 : ℕ
  x2 : ℕ
  y2 : ℕ
  s3 : ℕ
  x3 : ℕ
  y3 : ℕ
  deriving DecidableEq

def raw (a b c d : Bool) : List Basis :=
  let t0 : Sym := (a,false,false)
  let t1 : Sym := (b,false,false)
  let t2 : Sym := (c,false,false)
  let t3 : Sym := (d,false,false)
  words.map fun z =>
    ⟨exitMask 0 [t0,t1,t2,t3] z.1 initial, countMask 0 [t0,t1,t2,t3] z.1 initial, z.2,
      8 * countMask 0 [t0] z.1 initial + (if t0.1 then 0 else 16200),
      16200 + 2^0 * exitMask 1 [t1,t2,t3] z.1 initial,
      2^0 * countMask 1 [t1,t2,t3] z.1 initial,
      8 * countMask 1 [t1] z.1 initial + (if t1.1 then 0 else 16200),
      16200 + 2^1 * exitMask 2 [t2,t3] z.1 initial,
      2^1 * countMask 2 [t2,t3] z.1 initial,
      8 * countMask 2 [t2] z.1 initial + (if t2.1 then 0 else 16200),
      16200 + 2^2 * exitMask 3 [t3] z.1 initial,
      2^2 * countMask 3 [t3] z.1 initial,
      8 * countMask 3 [t3] z.1 initial + (if t3.1 then 0 else 16200),
      16200 + 2^3 * exitMask 4 [] z.1 initial,
      2^3 * countMask 4 [] z.1 initial⟩

def lookup : Bool → Bool → Bool → Bool → List Basis := raw

theorem lookup_eq (a b c d : Bool) : lookup a b c d = raw a b c d := rfl

def project (a b c d : Sym) (r : Basis) : RankAtom :=
  (r.a,r.b,
    ((if a.2.1 then r.s0 else 0) + (if a.2.2 then r.x0 else 0)) +
    ((if b.2.1 then r.s1 else 0) + (if b.2.2 then r.x1 else 0)) +
    ((if c.2.1 then r.s2 else 0) + (if c.2.2 then r.x2 else 0)) +
    ((if d.2.1 then r.s3 else 0) + (if d.2.2 then r.x3 else 0)),
    (if a.2.2 then r.y0 else 0) +
    (if b.2.2 then r.y1 else 0) +
    (if c.2.2 then r.y2 else 0) +
    (if d.2.2 then r.y3 else 0),r.w)

def quickRanks : Pattern → List RankAtom
  | [a,b,c,d] => (lookup a.1 b.1 c.1 d.1).map (project a b c d)
  | p => fastRanks p

theorem quickRanks_eq (p : Pattern) : quickRanks p = fastRanks p := by
  unfold quickRanks
  split
  · rw [lookup_eq,fastRanks_eq]
    simp only [raw,List.map_map,Function.comp_def,project,exitMask_eq,countMask_eq,
      a,b,x,y,exits,lose,clears,depart,List.length_cons,List.length_nil,Nat.add_zero,add_assoc,Nat.reduceAdd] <;> rfl
  · rfl

#print axioms lookup_eq
#print axioms quickRanks_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Reduced.ClosedBanks
