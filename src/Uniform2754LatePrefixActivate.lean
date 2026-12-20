import Uniform2754LatePrefixBudgets

/-! Decomposition of the fresh and counted branches of activation,
including the age checks and the pool adjustment for an ordered pair. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix

def sumTwo (f : Bool → ℚ) := f false + f true

def enabled (r : Row) (t : ℕ) (a : Bool) (gap : ℕ) :=
  a || (if t < r.start then t else t-r.start) >= gap

def restCount (r : Row) (s : State) (a c : Bool) :=
  s.slots r c - (a == c).toNat

def activation (r : Row) (t : ℕ) (s : State) (i next : ℕ) (a : Bool) (F : Move → ℚ) :=
  let size := s.slots r a
  if size = 0 then 0 else
  (if enabled r t a 9 then directSum s next (s.total r t a t 2049 size)
    (s.total r t a t 1024 size) (rebate r t s && !s.pending) a F else 0) +
  if i == s.center && enabled r t a 8 then
    sumTwo fun c =>
      let rest := restCount r s a c
      if enabled r t c 8 && rest > 0 then
        pairSum s next (s.total r t a (t+1) 1024 size)
          (s.total r t c (t+1) 1023 rest) a c F
      else 0
  else 0

variable (s : State) (price : Price) (r : Row) (t : ℕ) (f : State → ℚ) (m : Marks)

theorem norm_append (l u : List Move) :
    normSum s price r t f m (l ++ u) =
      normSum s price r t f m l + normSum s price r t f m u := by
  rw [normSum,normSum,normSum,List.map_append,List.sum_append,mul_add]

@[simp] theorem norm_nil : normSum s price r t f m [] = 0 := by simp [normSum]

theorem norm_two (g : Bool → List Move) :
    normSum s price r t f m ([false,true].flatMap g) =
      sumTwo fun c => normSum s price r t f m (g c) := by
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,sumTwo,norm_append]

theorem activate_sum (i next w : ℕ) (a : Bool) :
    normSum s price r t f m (activate r t s i next w a) =
      (w:ℚ)/4 * activation r t s i next a (resume price r t f s m) := by
  unfold activate activation enabled restCount
  dsimp only
  split
  · simp
  generalize (if t < r.start then t else t-r.start) = age
  rw [norm_append,mul_add ((w:ℚ)/4)]
  congr 1
  · split
    · exact direct_sum s next price r t f m _ _ _ _ _
    · simp
  · split
    · rw [norm_two]
      have scale (q : ℚ) (g : Bool → ℚ) : q * sumTwo g = sumTwo (fun c => q * g c) :=
        mul_add _ _ _
      rw [scale]
      apply congrArg sumTwo
      funext c
      split
      · exact pair_sum s next price r t f m _ _ _ _ _
      · simp
    · simp

#print axioms activate_sum
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix
