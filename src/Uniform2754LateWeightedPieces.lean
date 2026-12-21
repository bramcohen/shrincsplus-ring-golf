import Uniform2754LateWeightedPrice

/-! Partition the activation list into single draws and ordered pairs. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted


def direct (r : Row) (t : ℕ) (s : State) (n b : ℕ) (a : Bool) : List Move :=
  let size := s.slots r a
  let p := s.pending
  let k := s.center + 2
  if a || age r t ≥ 9 then
    let far := s.total r t a t 1024 size
    let near := s.total r t a t 2049 size
    [Move.mk n false a.toNat p .skip (b*(near+far)) (k+49) true,
     Move.mk n false a.toNat true .leave (b*far) (k+48+(rebate r t s && !p).toNat) true,
     Move.mk (n+1) false a.toNat p .join (b*near) (k+49) true]
  else []

def second (r : Row) (t : ℕ) (s : State) (n b : ℕ) (a c : Bool) : List Move :=
  let rest := s.slots r c - (a == c).toNat
  if (c || age r t ≥ 8) && rest > 0 then
    let inner := s.total r t a (t+1) 1024 (s.slots r a)
    let outer := s.total r t c (t+1) 1023 rest
    [Move.mk n true (a.toNat+c.toNat) s.pending .skip (b*inner*outer) (s.center+2+96) true]
  else []

def doubleDraw (r : Row) (t : ℕ) (s : State) (i n b : ℕ) (a : Bool) : List Move :=
  if i == s.center && (a || age r t ≥ 8) then
    [false,true].flatMap (second r t s n b a)
  else []

theorem activate_eq (r : Row) (t : ℕ) (s : State) (i n b : ℕ) (a : Bool) :
    activate r t s i n b a = if s.slots r a = 0 then [] else
      direct r t s n b a ++ doubleDraw r t s i n b a := by rfl

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
