import RootPrefixGeometry
namespace Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank
open Shared ShrincsGolfCandidate.CodeW Windows Credit Coverage Finset
open _root_.Short2755.Primary.Grid.Join.Measure RootPrice
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem product {A I : Type} [Fintype A] [Fintype I] [DecidableEq I] (f : I → A → ℚ) :
    umean (I → A) (fun w => ∏ s, f s (w s)) = ∏ s, umean A (f s) := by
  unfold umean
  rw [prod_div_distrib,Fintype.prod_sum f,prod_const,card_univ,Fintype.card_fun,Nat.cast_pow]

theorem commute {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℚ) :
    umean A (fun a => umean B (f a)) = umean B (fun b => umean A (fun a => f a b)) := by
  unfold umean
  rw [←sum_div,←sum_div,sum_comm,div_div,div_div,mul_comm]

variable (i : Fin 31) (B : Fin (load i) → Path) (R : Matrix (load i)) (j k : Fin 512)
def fraction (p : Path) (s : Fin 14) (m : Fin (load i) → Word) :=
  umean Word (passBit (16*2^layer i) p B s m)

def routeScore (p : Path) := coeff i j p * ∏ s, fraction i B p s (R s)

theorem collapse :
    preMass i (affix B R) j = umean Path (routeScore i B R j) := by
  unfold preMass
  rw [← umean_equiv perm, umean_prod]
  apply umean_congr
  intro p
  change umean Tape (fun w => preScore i (affix B R) j (pack p w)) = _
  simp_rw [factor]
  rw [umean_mul_left, product (fun s a => passBit (16*2^layer i) p B s (R s) a)]
  rfl

def one (p : Path) (s : Fin 14) := umean (Fin (load i) → Word) (fraction i B p s)
def two (p t : Path) (s : Fin 14) :=
  umean (Fin (load i) → Word) (fun m => fraction i B p s m * fraction i B t s m)

def first := umean Path (fun p => coeff i j p * ∏ s, one i B p s)
def pair := umean (Path × Path) (fun pt =>
  coeff i j pt.1 * coeff i k pt.2 * ∏ s, two i B pt.1 pt.2 s)

theorem linear :
    umean (Matrix (load i)) (fun X => preMass i (affix B X) j) = first i B j := by
  simp_rw [collapse]
  rw [commute]
  apply umean_congr
  intro p
  unfold routeScore one
  rw [umean_mul_left, product (fraction i B p)]

theorem quadratic :
    umean (Matrix (load i)) (fun X => preMass i (affix B X) j * preMass i (affix B X) k) =
      pair i B j k := by
  simp_rw [collapse, ← umean_prod_mul]
  rw [commute]
  apply umean_congr
  intro pt
  simp only [routeScore, mul_mul_mul_comm (coeff i j pt.1) _ (coeff i k pt.2), ←prod_mul_distrib]
  rw [umean_mul_left, product (fun s m => fraction i B pt.1 s m * fraction i B pt.2 s m)]
  rfl

theorem splitRows (f : (Fin (load i) → Front) → ℚ) :
    umean (Fin (load i) → Front) f =
      umean (Fin (load i) → Path) (fun v => umean (Matrix (load i)) (fun X => f (affix v X))) := by
  rw [←umean_equiv (routeSplit (load i)),umean_prod]
  rfl

theorem meanRow :
    umean (Fin (load i) → Front) (fun b => preMass i b j) =
      umean (Fin (load i) → Path) (fun v => first i v j) := by
  rw [splitRows]
  exact umean_congr (fun v => linear i v j)
theorem pairRow :
    umean (Fin (load i) → Front) (fun b => preMass i b j * preMass i b k) =
      umean (Fin (load i) → Path) (fun v => pair i v j k) := by
  rw [splitRows]
  exact umean_congr (fun v => quadratic i v j k)
#print axioms meanRow
#print axioms pairRow
end
end Short2755.Primary.Grid.Join.CoverageSplit.Ledger.Terminal.Rank
