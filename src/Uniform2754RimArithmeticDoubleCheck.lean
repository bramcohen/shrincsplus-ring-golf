import Uniform2754RimArithmeticDoubleRow
import Uniform2754RimArithmeticScaleQuadFront
import Uniform2754RimArithmeticOne
import Uniform2754RimArithmeticDefDouble
import Uniform2754RimArithmeticEndSecond
import Mathlib.Tactic.Eval
import Uniform2754RimArithmeticScaleDuo
import Uniform2754RimArithmeticDefSide
import Uniform2754RimArithmeticEndCuts
import Uniform2754RimArithmeticEndExact78Share2752
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
open Pool
set_option maxHeartbeats 16000000
set_option maxRecDepth 29000
section
section
def sideReduces (z : Cut) :=
  ∀ (g : Pattern → Cut → ℤ) (k : List Bool → ℤ),
    sideFront (fun p => g p (0,0)) = runSlots [5,4,3,2] z
      (fun p v d => g p v + (d:ℤ) * k (bits p))

def sideStep (K F : Matrix) (A : ℕ) (U V : Curve) (c : ℕ) :=
  dot c (K c) (fun i => A * U i + V i) + dot (c+1) (F c) U

theorem later_side {z : Cut} (red : sideReduces z) (c : ℕ) :
    later z c 1 = sideStep (aggregate sidePatterns 0) (aggregate sidePatterns 1)
      56 centerGuard (fun i => guards (0,0) i 1) c := by
  have e := red (base 56 centerGuard guards c) (fun s => slope centerGuard c (blank s))
  simp only [slope_bits] at e
  simp only [later,block,contract_one _ _ _ guards_center]
  rw [← e]
  simp only [sideFront,base,eval_add,eval_dot,sideStep]

def quadReduces (hs : List ℕ) :=
  ∀ (g k : Pattern → Cut → ℤ) (s : List Bool → ℤ),
    quadFront (fun p => g p (0,0)) k =
    runSlots hs (0,0) (fun p v d => g p v + (d:ℤ)*k p v + (d:ℤ)^2*s (bits p))

def twoStep (K F G D E : Matrix) (A : ℕ) (U V W L R : Curve) (c : ℕ) :=
  dot c (K c) (zeroTerm A U V W) +
  dot (c+1) (F c) (firstTerm A U V) +
  dot (c+2) (G c) U +
  (dot c (E c) (fun i => -2 * (L i + R i - 2 * V i)) +
   dot (c+1) (D c) (fun i => -2 * U i))

def CutMoment (E : Matrix) (c : ℕ) :=
  ∀ (i : ℕ) (g : Cut → ℤ),
    eval firstByCut (fun z => (kernel z.1 c 0 i : ℤ) * g z.2) =
    E c i * (g (0,1) + g (1,0) - 2 * g (0,0))

theorem first_column (E : Matrix) (c : ℕ) (he : CutMoment E c)
    (A : ℕ) (U : Curve) (T : Moments) :
    eval firstByCut (fun z => dot c (row z.1 c 0) (fun i => -2 * (A * U i + T z.2 i 1))) =
    dot c (E c) (fun i => -2 * (T (0,1) i 1 + T (1,0) i 1 - 2 * T (0,0) i 1)) := by
  simp only [dot,eval_map_sum,row]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  rw [he i (fun z => -2 * (A * U i + T z i 1))]
  ring

theorem block_two {hs : List ℕ} (red : quadReduces hs) (E : Matrix)
    (A : ℕ) (U : Curve) (T : Moments) (hu : ∀ z i, T z i 0 = U i)
    (c : ℕ) (he : CutMoment E c) :
    block hs A T (0,0) c 2 =
    twoStep (aggregate massPatterns 0) (aggregate massPatterns 1)
      (aggregate massPatterns 2) (aggregate costPatterns 1) E A U
      (fun i => T (0,0) i 1) (fun i => T (0,0) i 2)
      (fun i => T (0,1) i 1) (fun i => T (1,0) i 1) c := by
  simp only [block,contract_two A U T hu]
  rw [← red (baseTwo A U T c) (slopeTwo A U T c) (squareTwo U c)]
  simp only [quadFront,baseTwo,slopeTwo,eval_add,eval_dot,twoStep,first_column E c he]
  rw [firstByCut_forget (fun p => dot (c+1) (row p c 1) (fun i => -2 * U i)),eval_dot]

#print axioms block_two
end

theorem side_congr (K F K' F' : Matrix) (A : ℕ) (U V U' V' : Curve) (c : ℕ)
    (hk : ∀ i, K c i = K' c i) (hf : ∀ i, F c i = F' c i)
    (hu : ∀ i ≤ c+1, U i = U' i) (hv : ∀ i ≤ c, V i = V' i) :
    sideStep K F A U V c = sideStep K' F' A U' V' c := by
  unfold sideStep
  exact congrArg₂ (· + ·) (dot_congr _ _ _ _ _ hk (by intro i hi; rw [hu i (by omega),hv i hi]))
    (dot_congr _ _ _ _ _ hf hu)

theorem two_congr (K F G D K' F' G' D' E : Matrix) (A : ℕ)
    (U V W L R U' V' W' L' R' : Curve) (c : ℕ)
    (hk : ∀ i, K c i = K' c i) (hf : ∀ i, F c i = F' c i)
    (hg : ∀ i, G c i = G' c i) (hd : ∀ i, D c i = D' c i)
    (hu : ∀ i ≤ c+2, U i = U' i) (hv : ∀ i ≤ c+1, V i = V' i)
    (hw : ∀ i ≤ c, W i = W' i) (hl : ∀ i ≤ c, L i = L' i) (hr : ∀ i ≤ c, R i = R' i) :
    twoStep K F G D E A U V W L R c = twoStep K' F' G' D' E A U' V' W' L' R' c := by
  unfold twoStep
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_)
    (congrArg₂ (· + ·) ?_ ?_)
  · apply dot_congr _ _ _ _ _ hk
    intro i hi
    unfold zeroTerm
    rw [hu i (by omega),hv i (by omega),hw i hi]
  · apply dot_congr _ _ _ _ _ hf
    intro i hi
    unfold firstTerm
    rw [hu i (by omega),hv i hi]
  · exact dot_congr _ _ _ _ _ hg hu
  · apply dot_congr _ _ _ _ _ (fun _ => rfl)
    intro i hi
    rw [hl i hi,hr i hi,hv i (by omega)]
  · apply dot_congr _ _ _ _ _ hd
    intro i hi
    rw [hu i (by omega)]

theorem later_zero (z : Cut) (c : ℕ) : later z c 0 = centerStep centerGuard c :=
  center_block [5,4,3,2] rfl 56 guards centerGuard guards_center z c

end

section
def lateTwo (i : ℕ) := twoGuardValues[i]?.getD 0
def lateSide (i : ℕ) := sideGuardValues[i]?.getD 0
def laterTwo : List ℤ := eval% (List.range 77).map (twoStep centerPacked massOne massDouble costOne lastPacked 56 g0 g1 lateTwo lateSide lateSide)
def laterSide : List ℤ := eval% (List.range 78).map (sideStep centerPacked sideOne 56 g0 g1)
end

section
def side (i : ℕ) := laterSide[i]?.getD 0

theorem side_checked : (List.range 78).all
    (fun c => decide (sideStep centerPacked sideOne 56 g0 g1 c = side c)) = true := by
  decide +kernel

theorem side_eq {z : Cut} (red : sideReduces z) (i : ℕ) (hi : i ≤ 77) :
    side i = later z i 1 := by
  have e : sideStep centerPacked sideOne 56 g0 g1 i = side i :=
    of_decide_eq_true (List.all_eq_true.mp side_checked i (List.mem_range.mpr (by omega)))
  rw [← e,later_side red]
  apply side_congr
  · exact fun j => sidePacked_eq i j (by omega)
  · exact fun j => sideOne_pool i j hi
  · exact fun j _ => (centerGuard_eq j (by omega)).symm
  · exact fun j _ => (oneGuard_eq j (by omega)).symm

#print axioms side_eq
end

section
def g2 (i : ℕ) := twoGuardValues[i]?.getD 0
def gs (i : ℕ) := sideGuardValues[i]?.getD 0
def w (i : ℕ) := laterTwo[i]?.getD 0
def second (A : ℕ) (U V W S : Curve) :=
  twoStep centerPacked massOne massDouble costOne lastPacked A U V W S S

theorem second_eq {hs : List ℕ} (red : quadReduces hs)
    (A : ℕ) (T : Moments) (Z : Curve) (hz : ∀ z i, T z i 0 = Z i)
    (U V W S : Curve)
    (hu : ∀ i, i ≤ 78 → U i = Z i) (hv : ∀ i, i ≤ 77 → V i = T (0,0) i 1)
    (hw : ∀ i, i ≤ 76 → W i = T (0,0) i 2)
    (hl : ∀ i, i ≤ 77 → S i = T (0,1) i 1) (hr : ∀ i, i ≤ 77 → S i = T (1,0) i 1)
    (c : ℕ) (hc : c ≤ 76) :
    second A U V W S c = block hs A T (0,0) c 2 := by
  have e : CutMoment lastPacked c := fun i g => firstPacked_eq c i (by omega) g
  rw [block_two red lastPacked A Z T hz c e]
  unfold second
  apply two_congr
  · exact fun i => massPacked_eq c i (by omega)
  · exact fun i => massOne_pool c i (by omega)
  · exact fun i => massDouble_pool c i hc
  · exact fun i => costOne_eq c i (by omega)
  · exact fun i _ => hu i (by omega)
  · exact fun i _ => hv i (by omega)
  · exact fun i _ => hw i (by omega)
  · exact fun i _ => hl i (by omega)
  · exact fun i _ => hr i (by omega)

theorem w_checked : (List.range 77).all
    (fun c => decide (second 56 g0 g1 g2 gs c = w c)) = true := by decide +kernel

theorem w_eq (i : ℕ) (hi : i ≤ 76) : w i = later (0,0) i 2 := by
  have e : second 56 g0 g1 g2 gs i = w i :=
    of_decide_eq_true (List.all_eq_true.mp w_checked i (List.mem_range.mpr (by omega)))
  exact e.symm.trans (second_eq (hs:=[5,4,3,2]) quadFront_late 56 guards centerGuard guards_center
    g0 g1 g2 gs (fun j h => (centerGuard_eq j h).symm) (fun j h => (oneGuard_eq j h).symm)
    (fun j h => (twoGuard_eq j h).symm) (fun j h => (leftGuard_eq j h).symm)
    (fun j h => (rightGuard_eq j h).symm) i hi)

#print axioms w_eq
end

theorem two_checked : (List.range 77).all
    (fun c => decide (second 179 u v w side c = (get (lookup candidate78 c) 2 : ℤ))) = true := by
  decide +kernel

theorem numerator_two_checked (c : ℕ) (hc : c ≤ 76) :
    numerator c 2 = (get (lookup candidate78 c) 2 : ℤ) := by
  have e : second 179 u v w side c = (get (lookup candidate78 c) 2 : ℤ) :=
    of_decide_eq_true (List.all_eq_true.mp two_checked c (List.mem_range.mpr (by omega)))
  exact (second_eq (hs:=[9,8,7,6]) quadFront_early 179 later (centerStep centerGuard)
    later_zero u v w side u_eq v_later w_eq (side_eq sideFront_left)
      (side_eq sideFront_right) c hc).symm.trans e

#print axioms numerator_two_checked
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Rolling.RimArithmetic.Linear
