import Uniform2754RimArithmeticScaleFront
import Uniform2754RimArithmeticCenterProof
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
set_option maxHeartbeats 2000000

def routeKey (z : Route) := 64 * patternKey z.1 + 8 * z.2.1 + z.2.2

def maskKey (p : List Bool) := p.foldl (fun n b => 2*n+b.toNat) 0

def cutCosts (L : Hist Row) (R : Cut → Hist Row) :=
  compress routeKey (allRoutes (costRoutes L) (fun v => countRoutes (R v)) ++
    allRoutes (countRoutes L) (fun v => costRoutes (R v)))

def squares (L : Hist Row) := compact L (fun d => (d:ℤ)^2)

def masks (L : Hist Route) : Hist (List Bool) := L.map fun z => (bits z.1.1,z.2)

theorem eval_masks (L : Hist Route) (g : List Bool → ℤ) :
    eval (masks L) g = eval L (fun z => g (bits z.1)) := by
  simp only [masks,eval,List.map_map,Function.comp_def]

def squareMasks (L : Hist Row) (R : Cut → Hist Row) :=
  let cross := allRoutes (costRoutes L) (fun v => costRoutes (R v))
  compress maskKey (masks
    (allRoutes (squares L) (fun v => countRoutes (R v)) ++ cross ++ cross ++
      allRoutes (countRoutes L) (fun v => squares (R v))))

def linearMasks (L : Hist Row) (R : Cut → Hist Row) :=
  compress maskKey (masks (cutCosts L R))

theorem retain (L : Hist Row) (R : Cut → Hist Row) (g : Pattern → ℤ) :
    eval (cutCosts L R) (fun z => g z.1) = eval (firstRows L R) g := by
  simp only [cutCosts,firstRows,eval_compress,eval_append,allRoutes,allPatterns,eval_bind,eval_emit]

theorem quad_combine (L : Hist Row) (R : Cut → Hist Row)
    (g0 g1 : Pattern → Cut → ℤ) (g2 : List Bool → ℤ) :
    eval (massRows L R) (fun z => g0 z.1 z.2) +
    eval (cutCosts L R) (fun z => g1 z.1 z.2) +
    eval (squareMasks L R) g2 =
    halves L R (fun p v d => g0 p v + (d:ℤ)*g1 p v + (d:ℤ)^2*g2 (bits p)) := by
  have e (x y z : ℤ) :
      (x+y)^2*z = x^2*z + x*(y*z) + x*(y*z) + y^2*z := by ring
  simp only [massRows,cutCosts,squareMasks,eval_compress,eval_masks,allRoutes,eval_append,
    eval_bind,eval_emit,countRoutes,costRoutes,squares,eval_compact,one_mul,halves,Nat.cast_add,
    e,add_mul,eval_add,eval_left]

theorem quad_reduce {H : ℕ} (B : Bank H) (K : Bank (H-2)) (u : Cut)
    (g0 g1 : Pattern → Cut → ℤ) (g2 : List Bool → ℤ) :
    runSlots [H,H-1,H-2,H-2-1] u
      (fun p v d => g0 p v + (d:ℤ)*g1 p v + (d:ℤ)^2*g2 (bits p)) =
    eval (massRows (B.val u) K.val) (fun z => g0 z.1 z.2) +
    eval (cutCosts (B.val u) K.val) (fun z => g1 z.1 z.2) +
    eval (squareMasks (B.val u) K.val) g2 := by
  rw [quad_combine,B.property,K.property]
  exact run_halves [H,H-1] [H-2,H-2-1] u _

theorem side_reduce {H : ℕ} (B : Bank H) (K : Bank (H-2)) (u : Cut)
    (g0 : Pattern → Cut → ℤ) (g1 : List Bool → ℤ) :
    runSlots [H,H-1,H-2,H-2-1] u (fun p v d => g0 p v + (d:ℤ)*g1 (bits p)) =
    eval (massRows (B.val u) K.val) (fun z => g0 z.1 z.2) +
    eval (linearMasks (B.val u) K.val) g1 := by
  rw [← affine_eq B K u g0 (fun p => g1 (bits p)),affine,linearMasks,eval_compress,eval_masks]
  rw [retain _ _ (fun p => g1 (bits p))]

#print axioms quad_reduce
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Pool
