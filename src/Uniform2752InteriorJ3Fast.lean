import Uniform2752InteriorJ3Vec

/-! The packed profile with the lane vector carried across stages. `kLoopF`
keeps the falling factorials `R.map (falling · (m + k))` of the current stage and
advances them by one product per lane, and takes the packed ones vector `ONE` as
an argument. `profVecF_eq`: started from `R.map (falling · m)` and
`ONE = pk W (replicate R.length 1)`, it is `profVec`. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef

def ptermX (W V : Nat) (menu xs : List Nat) (ONE A Z : Nat) : Option Nat :=
  let x0 := xs.foldl max 0
  if x0 = 0 then some 0 else
  let s := shiftFor menu (x0 * Z)
  let C := A * 2 ^ s / Z
  if 0 < Z ∧ x0 * Z ≤ 2 ^ s ∧ x0 * C + (2 ^ s - 1) < 2 ^ (s + V) ∧ s + V ≤ W then
    some (((pk W xs * C + (2 ^ s - 1) * ONE) >>> s) &&& ((2 ^ V - 1) * ONE))
  else none

theorem pterm_X (W V : Nat) (menu R : List Nat) (A Z lo hi t : Nat) :
    pterm W V menu R A Z lo hi t = ptermX W V menu (masked R lo hi t) (pk W (List.replicate R.length 1)) A Z := by
  have e : (masked R lo hi t).length = R.length := by simp [masked]
  unfold pterm ptermX
  dsimp only
  rw [e]

def maskedF (R FR : List Nat) (lo hi : Nat) : List Nat :=
  List.zipWith (fun r f => if lo ≤ r ∧ r < hi then f else 0) R FR

theorem maskedF_eq (lo hi t : Nat) : ∀ R : List Nat, maskedF R (R.map (falling · t)) lo hi = masked R lo hi t := by
  intro R
  induction R with
  | nil => rfl
  | cons r R ih =>
    unfold maskedF masked at *
    simp only [List.map_cons, List.zipWith_cons_cons]
    rw [ih]

def stepF (R FR : List Nat) (t : Nat) : List Nat := List.zipWith (fun r f => f * (r - t)) R FR

theorem stepF_eq (t : Nat) : ∀ R : List Nat, stepF R (R.map (falling · t)) t = R.map (falling · (t + 1)) := by
  intro R
  induction R with
  | nil => rfl
  | cons r R ih =>
    unfold stepF at *
    simp only [List.map_cons, List.zipWith_cons_cons]
    rw [ih]
    rfl

def stageRowF (W V : Nat) (menu R FR : List Nat) (ONE : Nat) (i m g : Nat) (c : Int) (k lo hi h : Nat) : Option Nat :=
  let d := max 1 (4 * g * T)
  let t := m + k
  if hi ≤ lo ∨ hi ≤ t then some 0 else
  let A0 := (12 * g) ^ k
  let Zb := B ^ t * cprod c k
  if h < CUT then
    (if i ≤ h ∧ h - i ≤ k then ptermX W V menu (maskedF R FR lo hi) ONE (A0 * paL i k (h - i) * SCALE) (Zb * qbL d (h - i))
     else some 0)
  else if i + k < CUT then some 0
  else
    let l := lSearch i k d k (CUT - i)
    ptermX W V menu (maskedF R FR lo hi) ONE (A0 * paL i k l * SCALE) (Zb * qbL d l)

theorem stageRowF_eq (W V : Nat) (menu R : List Nat) (i m g : Nat) (c : Int) (k lo hi h : Nat) :
    stageRowF W V menu R (R.map (falling · (m + k))) (pk W (List.replicate R.length 1)) i m g c k lo hi h =
      stageRow W V menu R i m g c k lo hi h := by
  unfold stageRowF stageRow
  simp only [maskedF_eq, pterm_X]

def stageVecF (W V : Nat) (menu R FR : List Nat) (ONE : Nat) (i m g : Nat) (c : Int) (k lo hi : Nat) :
    List (Option Nat) :=
  (List.range (CUT + 1 - min i CUT)).map fun jj => stageRowF W V menu R FR ONE i m g c k lo hi (min i CUT + jj)

theorem stageVecF_eq (W V : Nat) (menu R : List Nat) (i m g : Nat) (c : Int) (k lo hi : Nat) :
    stageVecF W V menu R (R.map (falling · (m + k))) (pk W (List.replicate R.length 1)) i m g c k lo hi =
      stageVec W V menu R i m g c k lo hi := by
  unfold stageVecF stageVec
  simp only [stageRowF_eq]

def kLoopF (W V : Nat) (menu R : List Nat) (ONE : Nat) (q i m g : Nat) (c : Int) :
    Nat → Nat → Nat → List (Option Nat) → List Nat → List (Option Nat)
  | 0, _, _, acc, _ => acc
  | f + 1, k, hi, acc, FR =>
    let acc' := List.zipWith addO acc (stageVecF W V menu R FR ONE i m g c k (loAt q m g c k) hi)
    if k < KOf q m c then kLoopF W V menu R ONE q i m g c f (k + 1) (min hi (U m g (dOf g) c k)) acc' (stepF R FR (m + k))
    else acc'

theorem kLoopF_eq (W V : Nat) (menu R : List Nat) (q i m g : Nat) (c : Int) :
    ∀ f k hi acc, kLoopF W V menu R (pk W (List.replicate R.length 1)) q i m g c f k hi acc (R.map (falling · (m + k))) =
      kLoop W V menu R q i m g c f k hi acc := by
  intro f
  induction f with
  | zero => intro k hi acc; rfl
  | succ f ih =>
    intro k hi acc
    unfold kLoopF kLoop
    simp only [stageVecF_eq, stepF_eq]
    split_ifs
    · rw [← ih]; rfl
    · rfl

def profVecF (W V : Nat) (menu R : List Nat) (ONE : Nat) (q i m g : Nat) (c : Int) (F0 : List Nat) :
    List (Option Nat) :=
  kLoopF W V menu R ONE q i m g c (KOf q m c + 1) 0 61 (List.replicate (CUT + 1 - min i CUT) (some 0)) F0

theorem profVecF_eq (W V : Nat) (menu R : List Nat) (q i m g : Nat) (c : Int) :
    profVecF W V menu R (pk W (List.replicate R.length 1)) q i m g c (R.map (falling · m)) =
      profVec W V menu R q i m g c :=
  kLoopF_eq W V menu R q i m g c _ 0 61 _

end Uniform2752InteriorJ3
