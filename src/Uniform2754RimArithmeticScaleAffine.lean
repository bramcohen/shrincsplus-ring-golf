import Uniform2754RimArithmeticScaleBanks
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxHeartbeats 1200000

abbrev Route := Pattern × Cut

def regroup (L : Hist Row) : Hist (Route × ℕ) :=
  L.map fun z => (((z.1.1,z.1.2.1),z.1.2.2),z.2)

/-- Contract the cost before composing two-slot histograms. Drop every
route whose signed moment vanishes, even when its raw census is nonempty. -/
def compact (L : Hist Row) (r : ℕ → ℤ) : Hist Route :=
  ((grouped (regroup L)).map fun z => (z.1,eval z.2 r)).filter fun z => z.2 != 0

theorem eval_compact (L : Hist Row) (r : ℕ → ℤ) (g : Route → ℤ) :
    eval (compact L r) g =
    eval L (fun z => r z.2.2 * g (z.1,z.2.1)) := by
  have drop (M : Hist Route) :
      eval (M.filter fun z => z.2 != 0) g = eval M g := by
    induction M with
    | nil => rfl
    | cons z M ih =>
      by_cases h : z.2 = 0 <;> simp [h,eval_cons,ih]
  have e := grouped_sum (α:=Route) (β:=ℕ) (regroup L) (fun z d => r d * g z)
  simp only [eval_right] at e
  rw [compact,drop]
  refine Eq.trans ?_ (e.trans ?_)
  · simp only [eval,List.map_map,Function.comp_def]
  · simp only [regroup,eval,List.map_map,Function.comp_def]

def countRoutes (L : Hist Row) := compact L (fun _ => 1)
def costRoutes (L : Hist Row) := compact L (fun d => d)

def allRoutes (P : Hist Route) (Q : Cut → Hist Route) : Hist Route :=
  bind P fun x => bind (Q x.2) fun y => emit (x.1++y.1,y.2)

def allPatterns (P : Hist Route) (Q : Cut → Hist Route) : Hist Pattern :=
  bind P fun x => bind (Q x.2) fun y => emit (x.1++y.1)

def patternKey (p : Pattern) : ℕ :=
  p.foldl (fun n s => 8*n + 4*s.1.toNat + 2*s.2.1.toNat + s.2.2.toNat) 0

def massRows (L : Hist Row) (R : Cut → Hist Row) :=
  allRoutes (countRoutes L) (fun v => countRoutes (R v))

def firstRows (L : Hist Row) (R : Cut → Hist Row) :=
  compress patternKey (allPatterns (costRoutes L) (fun v => countRoutes (R v)) ++
    allPatterns (countRoutes L) (fun v => costRoutes (R v)))

def affine {H : ℕ} (B : Bank H) (K : Bank (H-2)) (u : Cut) (g0 : Pattern → Cut → ℤ)
    (g1 : Pattern → ℤ) :=
  eval (massRows (B.val u) K.val) (fun z => g0 z.1 z.2) +
    eval (firstRows (B.val u) K.val) g1

private theorem combine (L : Hist Row) (R : Cut → Hist Row) (g0 : Pattern → Cut → ℤ)
    (g1 : Pattern → ℤ) :
    eval (massRows L R) (fun z => g0 z.1 z.2) + eval (firstRows L R) g1 =
    halves L R (fun p v d => g0 p v + (d:ℤ)*g1 p) := by
  simp only [massRows,firstRows,allRoutes,allPatterns,eval_compress,eval_append,eval_bind,
    eval_emit,countRoutes,costRoutes,eval_compact,one_mul,halves,Nat.cast_add,add_mul,eval_add,
    eval_left]

theorem affine_eq {H : ℕ} (B : Bank H) (K : Bank (H-2)) (u : Cut) (g0 : Pattern → Cut → ℤ)
    (g1 : Pattern → ℤ) :
    affine B K u g0 g1 =
    runSlots [H,H-1,H-2,H-2-1] u (fun p v d => g0 p v + (d:ℤ)*g1 p) := by
  rw [affine,combine,B.property,K.property]
  exact (run_halves [H,H-1] [H-2,H-2-1] u _).symm

#print axioms affine_eq
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
