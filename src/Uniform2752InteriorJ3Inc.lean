import Uniform2752InteriorJ3Fast

/-! The rows of a stage with running products, as the `levels` loop computes
them: `rowsLo` walks the levels `l = 0, 1, …` below the cut keeping `paL` and
`qbL`, and `lsearchP` runs `lSearch` with the same products. `stageVecI_eq`: the
rows equal `stageVecF`; `profVecI_eq`: the profile equals `profVec`. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef

theorem paL_succ (i k l : Nat) : paL i k (l + 1) = paL i k l * ((i + l + 1) * (k - l) * 1024) := by
  rw [paL_eq, paL_eq, pa_succ]

theorem qbL_succ (d l : Nat) : qbL d (l + 1) = qbL d l * ((l + 1) * d) := by
  rw [qbL_eq, qbL_eq, qb_succ]

def rowsLo (W V : Nat) (menu xs : List Nat) (ONE A0 Zb i k d : Nat) :
    Nat → Nat → Nat → Nat → List (Option Nat)
  | 0, _, _, _ => []
  | f + 1, l, a, b =>
    (if l ≤ k then ptermX W V menu xs ONE (A0 * a * SCALE) (Zb * b) else some 0) ::
      rowsLo W V menu xs ONE A0 Zb i k d f (l + 1) (a * ((i + l + 1) * (k - l) * 1024)) (b * ((l + 1) * d))

theorem rowsLo_eq (W V : Nat) (menu xs : List Nat) (ONE A0 Zb i k d : Nat) : ∀ f l,
    rowsLo W V menu xs ONE A0 Zb i k d f l (paL i k l) (qbL d l) =
      (List.range f).map fun jj => if l + jj ≤ k then
        ptermX W V menu xs ONE (A0 * paL i k (l + jj) * SCALE) (Zb * qbL d (l + jj)) else some 0 := by
  intro f
  induction f with
  | zero => intro l; rfl
  | succ f ih =>
    intro l
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    unfold rowsLo
    rw [← paL_succ, ← qbL_succ, ih (l + 1)]
    congr 1
    apply List.map_congr_left
    intro jj _
    simp only [Function.comp, Nat.add_assoc, Nat.add_comm 1 jj]

def lsearchP (i k d : Nat) : Nat → Nat → Nat → Nat → Nat × Nat × Nat
  | 0, l, a, b => (l, a, b)
  | f + 1, l, a, b =>
    if l < k ∧ ¬ ((i + l + 1) * (k - l) * 1024 ≤ (l + 1) * d) then
      lsearchP i k d f (l + 1) (a * ((i + l + 1) * (k - l) * 1024)) (b * ((l + 1) * d))
    else (l, a, b)

theorem lsearchP_eq (i k d : Nat) : ∀ f l, lsearchP i k d f l (paL i k l) (qbL d l) =
    (lSearch i k d f l, paL i k (lSearch i k d f l), qbL d (lSearch i k d f l)) := by
  intro f
  induction f with
  | zero => intro l; rfl
  | succ f ih =>
    intro l
    unfold lsearchP lSearch
    split_ifs
    · rw [← paL_succ, ← qbL_succ, ih (l + 1)]
    · rfl

def stageVecI (W V : Nat) (menu R FR : List Nat) (ONE : Nat) (i m g : Nat) (c : Int) (k lo hi : Nat) :
    List (Option Nat) :=
  let d := max 1 (4 * g * T)
  let t := m + k
  if hi ≤ lo ∨ hi ≤ t then List.replicate (CUT + 1 - min i CUT) (some 0) else
  let A0 := (12 * g) ^ k
  let Zb := B ^ t * cprod c k
  let xs := maskedF R FR lo hi
  rowsLo W V menu xs ONE A0 Zb i k d (CUT - min i CUT) 0 1 1 ++
    [if i + k < CUT then some 0 else
      let r := lsearchP i k d k (CUT - i) (paL i k (CUT - i)) (qbL d (CUT - i))
      ptermX W V menu xs ONE (A0 * r.2.1 * SCALE) (Zb * r.2.2)]

theorem rowF_lo (W V : Nat) (menu R FR : List Nat) (ONE : Nat) (i m g : Nat) (c : Int) (k lo hi : Nat)
    (hg : ¬(hi ≤ lo ∨ hi ≤ m + k)) (jj : Nat) (hj : min i CUT + jj < CUT) :
    stageRowF W V menu R FR ONE i m g c k lo hi (min i CUT + jj) =
      if 0 + jj ≤ k then ptermX W V menu (maskedF R FR lo hi) ONE ((12 * g) ^ k * paL i k (0 + jj) * SCALE)
        (B ^ (m + k) * cprod c k * qbL (max 1 (4 * g * T)) (0 + jj)) else some 0 := by
  have hi' : min i CUT = i := by unfold CUT at *; omega
  unfold stageRowF
  dsimp only
  rw [if_neg hg, if_pos hj, hi']
  have e : i + jj - i = jj := by omega
  rw [Nat.zero_add, e]
  by_cases h : jj ≤ k
  · rw [if_pos ⟨by omega, h⟩, if_pos h]
  · rw [if_neg (by omega), if_neg h]

theorem rowF_hi (W V : Nat) (menu R FR : List Nat) (ONE : Nat) (i m g : Nat) (c : Int) (k lo hi : Nat)
    (hg : ¬(hi ≤ lo ∨ hi ≤ m + k)) :
    stageRowF W V menu R FR ONE i m g c k lo hi (min i CUT + (CUT - min i CUT)) =
      if i + k < CUT then some 0 else
        let r := lsearchP i k (max 1 (4 * g * T)) k (CUT - i) (paL i k (CUT - i)) (qbL (max 1 (4 * g * T)) (CUT - i))
        ptermX W V menu (maskedF R FR lo hi) ONE ((12 * g) ^ k * r.2.1 * SCALE) (B ^ (m + k) * cprod c k * r.2.2) := by
  have e : min i CUT + (CUT - min i CUT) = CUT := by unfold CUT; omega
  rw [e]
  unfold stageRowF
  dsimp only
  rw [if_neg hg, if_neg (Nat.lt_irrefl _)]
  split_ifs
  · rfl
  · rw [lsearchP_eq]

theorem stageVecI_eq (W V : Nat) (menu R FR : List Nat) (ONE : Nat) (i m g : Nat) (c : Int) (k lo hi : Nat) :
    stageVecI W V menu R FR ONE i m g c k lo hi = stageVecF W V menu R FR ONE i m g c k lo hi := by
  unfold stageVecI stageVecF
  dsimp only
  have hn : CUT + 1 - min i CUT = (CUT - min i CUT) + 1 := by unfold CUT; omega
  by_cases hg : hi ≤ lo ∨ hi ≤ m + k
  · rw [if_pos hg]
    have e : (fun jj => stageRowF W V menu R FR ONE i m g c k lo hi (min i CUT + jj)) = fun _ => some 0 := by
      funext jj
      unfold stageRowF
      dsimp only
      rw [if_pos hg]
    rw [e, List.map_const', List.length_range]
  · rw [if_neg hg, hn, List.range_succ, List.map_append, List.map_singleton, rowF_hi W V menu R FR ONE i m g c k lo hi hg]
    congr 1
    rw [show rowsLo W V menu (maskedF R FR lo hi) ONE ((12 * g) ^ k) (B ^ (m + k) * cprod c k) i k (max 1 (4 * g * T))
        (CUT - min i CUT) 0 1 1 = rowsLo W V menu (maskedF R FR lo hi) ONE ((12 * g) ^ k) (B ^ (m + k) * cprod c k) i k
        (max 1 (4 * g * T)) (CUT - min i CUT) 0 (paL i k 0) (qbL (max 1 (4 * g * T)) 0) from rfl, rowsLo_eq]
    apply List.map_congr_left
    intro jj hjj
    rw [rowF_lo W V menu R FR ONE i m g c k lo hi hg jj (by have := List.mem_range.mp hjj; omega)]

def kLoopI (W V : Nat) (menu R : List Nat) (ONE : Nat) (q i m g : Nat) (c : Int) :
    Nat → Nat → Nat → List (Option Nat) → List Nat → List (Option Nat)
  | 0, _, _, acc, _ => acc
  | f + 1, k, hi, acc, FR =>
    let acc' := List.zipWith addO acc (stageVecI W V menu R FR ONE i m g c k (loAt q m g c k) hi)
    if k < KOf q m c then kLoopI W V menu R ONE q i m g c f (k + 1) (min hi (U m g (dOf g) c k)) acc' (stepF R FR (m + k))
    else acc'

theorem kLoopI_eq (W V : Nat) (menu R : List Nat) (ONE : Nat) (q i m g : Nat) (c : Int) :
    ∀ f k hi acc FR, kLoopI W V menu R ONE q i m g c f k hi acc FR = kLoopF W V menu R ONE q i m g c f k hi acc FR := by
  intro f
  induction f with
  | zero => intro k hi acc FR; rfl
  | succ f ih =>
    intro k hi acc FR
    unfold kLoopI kLoopF
    simp only [stageVecI_eq]
    split_ifs
    · rw [ih]
    · rfl

def profVecI (W V : Nat) (menu R : List Nat) (ONE : Nat) (q i m g : Nat) (c : Int) (F0 : List Nat) :
    List (Option Nat) :=
  kLoopI W V menu R ONE q i m g c (KOf q m c + 1) 0 61 (List.replicate (CUT + 1 - min i CUT) (some 0)) F0

theorem profVecI_eq (W V : Nat) (menu R : List Nat) (q i m g : Nat) (c : Int) :
    profVecI W V menu R (pk W (List.replicate R.length 1)) q i m g c (R.map (falling · m)) =
      profVec W V menu R q i m g c :=
  (kLoopI_eq W V menu R _ q i m g c _ 0 61 _ _).trans (profVecF_eq W V menu R q i m g c)

end Uniform2752InteriorJ3
