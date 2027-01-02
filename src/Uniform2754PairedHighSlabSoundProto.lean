import Uniform2754PairedHighSlabKernelProto
import Uniform2754PairedHighFast
import Alias29ContactsPairStrideProof

/-!
Soundness proof for `Uniform2754PairedHighSlabKernelProto`:
proves `scalarBroad u b q B = sharedBroad u b q B` and
`scalarRunHit u b q B z lo n f = runHit (sharedBroad u b q B) z lo n f`
with no placeholders, no native evaluation, and no extra dependencies.
-/

namespace Alias29.PairLite.Tape.P2Kernel
open FastRows Finset Short2755.Primary.RootGame.Alias29.Reentry.Paired.RapidRank
open scoped Classical

set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

private theorem strictCons_eq (x : ℕ) (xs : List ℕ) : strictCons x xs = x :: xs := by
  cases x <;> cases xs <;> rfl

private theorem forceList_eq {α : Type} (p : List ℕ) (k : List ℕ → α) :
    forceList p k = k p := by
  cases p <;> rfl

private theorem strictPolyListCons_eq (p : List ℕ) (ps : List (List ℕ)) :
    strictPolyListCons p ps = p :: ps := by
  unfold strictPolyListCons
  rw [forceList_eq]
  cases ps <;> rfl

private theorem strictTripleCons_eq (x : List ℕ × List ℕ × List ℕ)
    (xs : List (List ℕ × List ℕ × List ℕ)) :
    strictTripleCons x xs = x :: xs := by
  cases xs <;> rfl

private def polyEval : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, X => c + X * polyEval cs X

private def polySum : List ℕ → ℕ
  | [] => 0
  | c :: cs => c + polySum cs

private def coeffAt : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: cs, n + 1 => coeffAt cs n

private def polyLe (p q : List ℕ) : Prop :=
  ∀ n, coeffAt p n ≤ coeffAt q n

private theorem polyEval_one (p : List ℕ) : polyEval p 1 = polySum p := by
  induction p with
  | nil => rfl
  | cons c cs ih => simp [polyEval, polySum, ih]

private theorem polyEval_add (p q : List ℕ) (X : ℕ) :
    polyEval (polyAdd p q) X = polyEval p X + polyEval q X := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyEval]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, polyEval]
    | cons b bs =>
      simp only [polyAdd, strictCons_eq, polyEval, ih]
      ring

private theorem polyEval_scale (k : ℕ) (p : List ℕ) (X : ℕ) :
    polyEval (polyScale k p) X = k * polyEval p X := by
  induction p with
  | nil => simp [polyScale, polyEval]
  | cons a as ih =>
    simp only [polyScale, strictCons_eq, polyEval, ih]
    ring

private theorem polyEval_mul (p q : List ℕ) (X : ℕ) :
    polyEval (polyMul p q) X = polyEval p X * polyEval q X := by
  induction p with
  | nil => simp [polyMul, polyEval]
  | cons a as ih =>
    simp only [polyMul, strictCons_eq, polyEval_add, polyEval_scale, polyEval, ih]
    ring

private theorem polyEval_pow (p : List ℕ) (n X : ℕ) :
    polyEval (polyPow p n) X = (polyEval p X) ^ n := by
  induction n with
  | zero => simp [polyPow, polyEval]
  | succ n ih =>
    simp only [polyPow, polyEval_mul, ih, Nat.pow_succ]
    ring

private theorem polySum_scale (M : ℕ) (p : List ℕ) :
    polySum (polyScale M p) = M * polySum p := by
  induction p with
  | nil => simp [polyScale, polySum]
  | cons a as ih =>
    simp only [polyScale, strictCons_eq, polySum, ih]
    ring

private theorem coeffAt_le_polySum (p : List ℕ) (n : ℕ) :
    coeffAt p n ≤ polySum p := by
  induction p generalizing n with
  | nil => simp [coeffAt, polySum]
  | cons a as ih =>
    cases n with
    | zero => simp [coeffAt, polySum]
    | succ n =>
      simp only [coeffAt, polySum]
      exact le_trans (ih n) (Nat.le_add_left _ _)

private theorem coeffAt_eq_zero_of_length_le (p : List ℕ) (n : ℕ) (h : p.length ≤ n) :
    coeffAt p n = 0 := by
  induction p generalizing n with
  | nil => rfl
  | cons a as ih =>
    cases n with
    | zero => simp at h
    | succ n =>
      simp only [coeffAt]
      exact ih n (by simpa using h)

private theorem coeffAt_polyAdd (p q : List ℕ) (n : ℕ) :
    coeffAt (polyAdd p q) n = coeffAt p n + coeffAt q n := by
  induction p generalizing q n with
  | nil => simp [polyAdd, coeffAt]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, coeffAt]
    | cons b bs =>
      cases n with
      | zero => simp [polyAdd, strictCons_eq, coeffAt]
      | succ n => simp [polyAdd, strictCons_eq, coeffAt, ih]

private theorem coeffAt_polyScale (k : ℕ) (p : List ℕ) (n : ℕ) :
    coeffAt (polyScale k p) n = k * coeffAt p n := by
  induction p generalizing n with
  | nil => simp [polyScale, coeffAt]
  | cons a as ih =>
    cases n with
    | zero => simp [polyScale, strictCons_eq, coeffAt]
    | succ n => simp [polyScale, strictCons_eq, coeffAt, ih]

private theorem polyLe_refl (p : List ℕ) : polyLe p p :=
  fun _ => le_rfl

private theorem polyLe_nil (q : List ℕ) : polyLe [] q :=
  fun _ => Nat.zero_le _

private theorem polyLe_add {p1 p2 q1 q2 : List ℕ}
    (hp : polyLe p1 p2) (hq : polyLe q1 q2) :
    polyLe (polyAdd p1 q1) (polyAdd p2 q2) := by
  intro n
  rw [coeffAt_polyAdd, coeffAt_polyAdd]
  exact Nat.add_le_add (hp n) (hq n)

private theorem polyLe_scale {k1 k2 : ℕ} {p1 p2 : List ℕ}
    (hk : k1 ≤ k2) (hp : polyLe p1 p2) :
    polyLe (polyScale k1 p1) (polyScale k2 p2) := by
  intro n
  rw [coeffAt_polyScale, coeffAt_polyScale]
  exact Nat.mul_le_mul hk (hp n)

private theorem polyLe_cons_zero {p1 p2 : List ℕ} (hp : polyLe p1 p2) :
    polyLe (0 :: p1) (0 :: p2) := by
  intro n
  cases n with
  | zero => exact le_rfl
  | succ n => exact hp n

private theorem polyLe_mul {p1 p2 q1 q2 : List ℕ}
    (hp : polyLe p1 p2) (hq : polyLe q1 q2) :
    polyLe (polyMul p1 q1) (polyMul p2 q2) := by
  induction p1 generalizing p2 with
  | nil => exact polyLe_nil _
  | cons a as ih =>
    cases p2 with
    | nil =>
      have ha0 : a = 0 := Nat.eq_zero_of_le_zero (hp 0)
      have has : polyLe as [] := fun n => hp (n + 1)
      have hrec := ih has
      intro n
      simp only [polyMul, strictCons_eq, coeffAt_polyAdd, coeffAt_polyScale, ha0, Nat.zero_mul,
        Nat.zero_add]
      cases n with
      | zero => simp [coeffAt]
      | succ n => exact hrec n
    | cons b bs =>
      have hab : a ≤ b := hp 0
      have has : polyLe as bs := fun n => hp (n + 1)
      simp only [polyMul, strictCons_eq]
      exact polyLe_add (polyLe_scale hab hq) (polyLe_cons_zero (ih has))

private theorem polyLe_pow {p1 p2 : List ℕ} (hp : polyLe p1 p2) (n : ℕ) :
    polyLe (polyPow p1 n) (polyPow p2 n) := by
  induction n with
  | zero => exact polyLe_refl [1]
  | succ n ih => exact polyLe_mul hp ih

private theorem polyEval_eq_zero_of_le_nil (p : List ℕ) (X : ℕ) (h : polyLe p []) :
    polyEval p X = 0 := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    have ha : a = 0 := Nat.eq_zero_of_le_zero (h 0)
    have has : polyLe as [] := fun n => h (n + 1)
    simp [polyEval, ha, ih has]

private theorem polyLe_eval {p q : List ℕ} (X : ℕ) (h : polyLe p q) :
    polyEval p X ≤ polyEval q X := by
  induction p generalizing q with
  | nil => simp [polyEval]
  | cons a as ih =>
    cases q with
    | nil =>
      rw [polyEval_eq_zero_of_le_nil (a :: as) X h]
      exact Nat.zero_le _
    | cons b bs =>
      simp only [polyEval]
      exact Nat.add_le_add (h 0) (Nat.mul_le_mul_left X (ih (fun n => h (n + 1))))

private theorem polyEval_sub (p q : List ℕ) (X : ℕ) (h : polyLe q p) :
    polyEval (polySub p q) X = polyEval p X - polyEval q X := by
  induction p generalizing q with
  | nil =>
    rw [polyEval_eq_zero_of_le_nil q X h]
    rfl
  | cons a as ih =>
    cases q with
    | nil => simp [polySub, polyEval]
    | cons b bs =>
      have hba : b ≤ a := h 0
      have hbs : polyLe bs as := fun n => h (n + 1)
      have hmul : X * polyEval bs X ≤ X * polyEval as X :=
        Nat.mul_le_mul_left X (polyLe_eval X hbs)
      simp only [polySub, strictCons_eq, polyEval, ih bs hbs, Nat.mul_sub_left_distrib]
      omega

private theorem polyEval_slotPoly (v : Bool) (j X : ℕ) :
    polyEval (slotPoly v j) X = Bare.slot v X j := by
  cases v <;> simp only [slotPoly, Bare.slot] <;> split_ifs <;> simp [polyEval] <;> ring

private theorem polyEval_activePoly (start : ℕ) (v : Bool) (j X : ℕ) :
    polyEval (activePoly start v j) X = Bare.active start v X j := by
  unfold activePoly Bare.active
  split_ifs
  · rfl
  · exact polyEval_slotPoly v j X

private theorem polyEval_askPoly (start : ℕ) (v s : Bool) (j X : ℕ) :
    polyEval (askPoly start v s j) X = Bare.ask start v X s j := by
  unfold askPoly Bare.ask
  cases s
  · simp [polyEval]
  · simp only [↓reduceIte]
    split_ifs
    · rfl
    · simp only [polyEval_scale, polyEval_add, polyEval_slotPoly, polyEval]
      ring

private theorem polyEval_uvPoly (start : ℕ) (v : Bool) (X : ℕ) :
    polyEval (uvPoly start v) X =
      (Bare.active start v X 0 + Bare.active start v X 1) +
        (Bare.active start v X 2 + Bare.active start v X 3) := by
  simp [uvPoly, polyEval_add, polyEval_activePoly]

private theorem slotPoly_true_le_false (j : ℕ) :
    polyLe (slotPoly true j) (slotPoly false j) := by
  intro n
  simp [slotPoly]
  split_ifs
  all_goals
    cases n with
    | zero => decide
    | succ n => exact Nat.le_refl _

private theorem activePoly_true_le_false (start j : ℕ) :
    polyLe (activePoly start true j) (activePoly start false j) := by
  unfold activePoly
  split_ifs
  · exact polyLe_refl []
  · exact slotPoly_true_le_false j

private theorem askPoly_true_le_false (start : ℕ) (s : Bool) (j : ℕ) :
    polyLe (askPoly start true s j) (askPoly start false s j) := by
  unfold askPoly
  cases s
  · exact polyLe_refl [2]
  · simp only [↓reduceIte]
    split_ifs
    · exact polyLe_refl []
    · exact polyLe_scale le_rfl (polyLe_add (polyLe_refl [16]) (slotPoly_true_le_false j))

private theorem uvPoly_true_le_false (start : ℕ) :
    polyLe (uvPoly start true) (uvPoly start false) :=
  polyLe_add
    (polyLe_add (activePoly_true_le_false start 0) (activePoly_true_le_false start 1))
    (polyLe_add (activePoly_true_le_false start 2) (activePoly_true_le_false start 3))

private theorem chargePoly_true_le_false (start d : ℕ) (i a c r : Bool) :
    polyLe (chargePoly start d true i a c r) (chargePoly start d false i a c r) := by
  dsimp only [chargePoly]
  generalize ((if c then 2 else 0) + (if r then 2 else 0)) +
    ((if i then 2 else 0) + (if a then 2 else 0)) = seats
  split_ifs
  · exact polyLe_refl []
  · exact polyLe_refl []
  · exact polyLe_scale le_rfl
      (polyLe_mul (polyLe_pow (uvPoly_true_le_false start) _)
        (polyLe_mul (askPoly_true_le_false start i 0)
          (polyLe_mul (askPoly_true_le_false start a 1)
            (polyLe_mul (askPoly_true_le_false start c 2)
              (askPoly_true_le_false start r 3)))))

private theorem polyEval_chargePoly (start d : ℕ) (v i a c r : Bool) (X : ℕ) :
    polyEval (chargePoly start d v i a c r) X = Bare.charge start d 0 true v X i a c r := by
  unfold chargePoly Bare.charge
  dsimp only
  simp only [↓reduceIte]
  by_cases hfee :
      PairLite.fall d (((if c then 2 else 0) + (if r then 2 else 0)) +
        ((if i then 2 else 0) + (if a then 2 else 0))) = 0
  · simp [hfee, polyEval]
  · rw [if_neg hfee, if_neg hfee]
    by_cases hzero :
        ((i && decide (0 < start)) || (a && decide (1 < start)) ||
          (c && decide (2 < start)) || (r && decide (3 < start))) = true
    · rw [if_pos hzero]
      have hzero' : (i = true ∧ 0 < start) ∨ (a = true ∧ 1 < start) ∨
          (c = true ∧ 2 < start) ∨ (r = true ∧ 3 < start) := by
        simpa [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc] using hzero
      have hseats :
          Bare.ask start v X i 0 * (Bare.ask start v X a 1 *
            (Bare.ask start v X c 2 * Bare.ask start v X r 3)) = 0 := by
        rcases hzero' with ⟨rfl, h0⟩ | ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
        · simp [Bare.ask, h0]
        · simp [Bare.ask, h1]
        · simp [Bare.ask, h2]
        · simp [Bare.ask, h3]
      simp [hseats, polyEval]
    · rw [if_neg hzero]
      by_cases hseats :
          Bare.ask start v X i 0 * (Bare.ask start v X a 1 *
            (Bare.ask start v X c 2 * Bare.ask start v X r 3)) = 0
      · rw [if_pos hseats]
        simp [polyEval_scale, polyEval_mul, polyEval_pow, polyEval_uvPoly, polyEval_askPoly,
          hseats]
      · rw [if_neg hseats]
        simp only [polyEval_scale, polyEval_mul, polyEval_pow, polyEval_uvPoly, polyEval_askPoly]
        ring

private theorem polyEval_claimPoly (start d : ℕ) (i : Bool) (tag X : ℕ) :
    polyEval (claimPoly start d i tag) X = Bare.claim start d 0 true X i tag := by
  have hterm : ∀ a c r : Bool,
      polyEval
        (let z := fun v => chargePoly start d v i a c r
         if i || a || c || r then (if tag = 2 then polyAdd (z false) (z true) else [])
         else if tag = 0 then polyScale 8 (z true)
         else if tag = 1 then polyScale 4 (polySub (z false) (z true))
         else []) X =
      (let z := fun v => Bare.charge start d 0 true v X i a c r
       if i || a || c || r then (if tag = 2 then z false + z true else 0)
       else if tag = 0 then 8 * z true
       else if tag = 1 then 4 * (z false - z true)
       else 0) := by
    intro a c r
    dsimp only
    split_ifs
    · simp [polyEval_add, polyEval_chargePoly]
    · rfl
    · simp [polyEval_scale, polyEval_chargePoly]
    · simp [polyEval_scale, polyEval_sub _ _ _ (chargePoly_true_le_false start d i a c r),
        polyEval_chargePoly]
    · rfl
  unfold claimPoly Bare.claim
  simp only [polyEval_add, hterm]

private theorem fall_eq_zero_of_lt (d m : ℕ) (h : d < m) : PairLite.fall d m = 0 := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hdk : d = k
    · subst hdk
      simp [PairLite.fall]
    · simp [PairLite.fall, ih (by omega)]

private theorem uvPowsDesc_head (uv : List ℕ) (m : ℕ) :
    ∃ rest, uvPowsDesc uv m = polyPow uv m :: rest := by
  induction m with
  | zero => exact ⟨[], rfl⟩
  | succ m ih =>
    rcases ih with ⟨rest, hrest⟩
    refine ⟨polyPow uv m :: rest, ?_⟩
    simp [uvPowsDesc, hrest, strictPolyListCons_eq, polyPow]

private theorem polyListAt_uvPowsDesc (uv : List ℕ) (maxD e : ℕ) (he : e ≤ maxD) :
    polyListAt (uvPowsDesc uv maxD) (maxD - e) = polyPow uv e := by
  induction maxD with
  | zero =>
    have : e = 0 := by omega
    subst e
    rfl
  | succ m ih =>
    rcases uvPowsDesc_head uv m with ⟨rest, hrest⟩
    by_cases hem : e = m + 1
    · subst hem
      simp [uvPowsDesc, hrest, strictPolyListCons_eq, polyListAt, polyPow]
    · have hle : e ≤ m := by omega
      have hsub : m + 1 - e = (m - e) + 1 := by omega
      rw [hsub]
      simp only [uvPowsDesc, hrest, strictPolyListCons_eq, polyListAt]
      rw [← hrest]
      exact ih hle

private theorem chargePolyCached_eq (maxD start d : ℕ) (hd : d ≤ maxD)
    (v i a c r : Bool) :
    chargePolyCached (uvPowsDesc (uvPoly start v) maxD) maxD start d v i a c r =
      chargePoly start d v i a c r := by
  unfold chargePolyCached chargePoly
  dsimp only
  rw [polyListAt_uvPowsDesc (uvPoly start v) maxD _ (le_trans (Nat.sub_le _ _) hd)]

private theorem claimPolyCached_eq (maxD start d : ℕ) (hd : d ≤ maxD)
    (i : Bool) (tag : ℕ) :
    claimPolyCached (uvPowsDesc (uvPoly start true) maxD)
      (uvPowsDesc (uvPoly start false) maxD) maxD start d i tag =
      claimPoly start d i tag := by
  unfold claimPolyCached claimPoly
  simp only [Bool.false_eq_true, ↓reduceIte, chargePolyCached_eq maxD start d hd]

private theorem length_polyAdd_le {p q : List ℕ} {m : ℕ}
    (hp : p.length ≤ m) (hq : q.length ≤ m) :
    (polyAdd p q).length ≤ m := by
  induction p generalizing q m with
  | nil => simpa [polyAdd] using hq
  | cons a as ih =>
    cases q with
    | nil => simpa [polyAdd] using hp
    | cons b bs =>
      cases m with
      | zero => simp at hp
      | succ m =>
        simp only [polyAdd, strictCons_eq, List.length_cons]
        exact Nat.succ_le_succ (ih (by simpa using hp) (by simpa using hq))

private theorem length_polySub_le {p q : List ℕ} {m : ℕ} (hp : p.length ≤ m) :
    (polySub p q).length ≤ m := by
  induction p generalizing q m with
  | nil => simp [polySub]
  | cons a as ih =>
    cases q with
    | nil => simpa [polySub] using hp
    | cons b bs =>
      cases m with
      | zero => simp at hp
      | succ m =>
        simp only [polySub, strictCons_eq, List.length_cons]
        exact Nat.succ_le_succ (ih (by simpa using hp))

private theorem length_polyScale (k : ℕ) (p : List ℕ) :
    (polyScale k p).length = p.length := by
  induction p with
  | nil => rfl
  | cons a as ih => simp [polyScale, strictCons_eq, ih]

private theorem length_polyMul_le {p q : List ℕ} {m n : ℕ}
    (hp : p.length ≤ m + 1) (hq : q.length ≤ n + 1) :
    (polyMul p q).length ≤ m + n + 1 := by
  induction m generalizing p with
  | zero =>
    cases p with
    | nil => simp [polyMul]
    | cons a as =>
      cases as with
      | nil =>
        simp only [polyMul, strictCons_eq]
        refine length_polyAdd_le ?_ (by simp)
        rw [length_polyScale]
        simpa using hq
      | cons b bs =>
        simp at hp
  | succ m ih =>
    cases p with
    | nil => simp [polyMul]
    | cons a as =>
      simp only [polyMul, strictCons_eq]
      refine length_polyAdd_le ?_ ?_
      · rw [length_polyScale]
        omega
      · simp only [List.length_cons]
        have hrec := ih (p := as) (by simpa using hp)
        omega

private theorem length_polyPow_le {uv : List ℕ} (huv : uv.length ≤ 2) (e : ℕ) :
    (polyPow uv e).length ≤ e + 1 := by
  induction e with
  | zero => simp [polyPow]
  | succ e ih =>
    simp only [polyPow]
    have hmul := length_polyMul_le (m := 1) (n := e) huv ih
    omega

private theorem length_slotPoly_le (v : Bool) (j : ℕ) :
    (slotPoly v j).length ≤ 2 := by
  unfold slotPoly
  split_ifs <;> simp

private theorem length_activePoly_le (start : ℕ) (v : Bool) (j : ℕ) :
    (activePoly start v j).length ≤ 2 := by
  unfold activePoly
  split_ifs
  · simp
  · exact length_slotPoly_le v j

private theorem length_uvPoly_le (start : ℕ) (v : Bool) :
    (uvPoly start v).length ≤ 2 :=
  length_polyAdd_le
    (length_polyAdd_le (length_activePoly_le start v 0) (length_activePoly_le start v 1))
    (length_polyAdd_le (length_activePoly_le start v 2) (length_activePoly_le start v 3))

private theorem length_askPoly_le (start : ℕ) (v s : Bool) (j : ℕ) :
    (askPoly start v s j).length ≤ (if s then 1 else 0) + 1 := by
  unfold askPoly
  cases s
  · simp
  · simp only [↓reduceIte]
    split_ifs
    · simp
    · rw [length_polyScale]
      exact length_polyAdd_le (by simp) (length_slotPoly_le v j)

private theorem length_chargePoly_le (start d : ℕ) (v i a c r : Bool) :
    (chargePoly start d v i a c r).length ≤ d + 1 := by
  unfold chargePoly
  dsimp only
  by_cases hfee :
      PairLite.fall d (((if c then 2 else 0) + (if r then 2 else 0)) +
        ((if i then 2 else 0) + (if a then 2 else 0))) = 0
  · rw [if_pos hfee]
    simp
  rw [if_neg hfee]
  by_cases hzero :
      ((i && decide (0 < start)) || (a && decide (1 < start)) ||
        (c && decide (2 < start)) || (r && decide (3 < start))) = true
  · rw [if_pos hzero]
    simp
  · rw [if_neg hzero]
    have hle : ((if c then 2 else 0) + (if r then 2 else 0)) +
        ((if i then 2 else 0) + (if a then 2 else 0)) ≤ d := by
      by_contra hlt
      exact hfee (fall_eq_zero_of_lt d _ (by omega))
    rw [length_polyScale]
    have h23 := length_polyMul_le (length_askPoly_le start v c 2) (length_askPoly_le start v r 3)
    have h123 := length_polyMul_le (length_askPoly_le start v a 1) h23
    have h0123 := length_polyMul_le (length_askPoly_le start v i 0) h123
    have hfree := length_polyPow_le (length_uvPoly_le start v)
      (d - (((if c then 2 else 0) + (if r then 2 else 0)) +
        ((if i then 2 else 0) + (if a then 2 else 0))))
    have htot := length_polyMul_le hfree h0123
    have hseats_bound :
        (if i then 1 else 0) + ((if a then 1 else 0) +
          ((if c then 1 else 0) + (if r then 1 else 0))) ≤
        ((if c then 2 else 0) + (if r then 2 else 0)) +
          ((if i then 2 else 0) + (if a then 2 else 0)) := by
      cases i <;> cases a <;> cases c <;> cases r <;> decide
    exact le_trans htot (by omega)

private theorem length_claimPoly_le (start d : ℕ) (i : Bool) (tag : ℕ) :
    (claimPoly start d i tag).length ≤ d + 1 := by
  have hterm : ∀ a c r : Bool,
      ((let z := fun v => chargePoly start d v i a c r
        if i || a || c || r then (if tag = 2 then polyAdd (z false) (z true) else [])
        else if tag = 0 then polyScale 8 (z true)
        else if tag = 1 then polyScale 4 (polySub (z false) (z true))
        else [])).length ≤ d + 1 := by
    intro a c r
    dsimp only
    split_ifs
    · exact length_polyAdd_le (length_chargePoly_le start d false i a c r)
        (length_chargePoly_le start d true i a c r)
    · simp
    · rw [length_polyScale]
      exact length_chargePoly_le start d true i a c r
    · rw [length_polyScale]
      exact length_polySub_le (length_chargePoly_le start d false i a c r)
    · simp
  unfold claimPoly
  exact length_polyAdd_le
    (length_polyAdd_le
      (length_polyAdd_le (hterm true true true) (hterm true true false))
      (length_polyAdd_le (hterm true false true) (hterm true false false)))
    (length_polyAdd_le
      (length_polyAdd_le (hterm false true true) (hterm false true false))
      (length_polyAdd_le (hterm false false true) (hterm false false false)))

private def mul15X (p : List ℕ) : List ℕ :=
  polyAdd (polyScale 15 p) (0 :: p)

private def iterMul15X : ℕ → List ℕ → List ℕ
  | 0, p => p
  | k + 1, p => mul15X (iterMul15X k p)

private theorem polyEval_mul15X (p : List ℕ) (X : ℕ) :
    polyEval (mul15X p) X = (15 + X) * polyEval p X := by
  simp only [mul15X, polyEval_add, polyEval_scale, polyEval]
  ring

private theorem polyEval_iterMul15X (k : ℕ) (p : List ℕ) (X : ℕ) :
    polyEval (iterMul15X k p) X = (15 + X) ^ k * polyEval p X := by
  induction k with
  | zero => simp [iterMul15X]
  | succ k ih =>
    simp only [iterMul15X, polyEval_mul15X, ih, Nat.pow_succ]
    ring

private theorem length_mul15X_le {p : List ℕ} {m : ℕ} (hp : p.length ≤ m) :
    (mul15X p).length ≤ m + 1 := by
  unfold mul15X
  refine length_polyAdd_le ?_ (by simpa using hp)
  rw [length_polyScale]
  omega

private theorem length_iterMul15X_le (k : ℕ) {p : List ℕ} {m : ℕ} (hp : p.length ≤ m) :
    (iterMul15X k p).length ≤ k + m := by
  induction k with
  | zero => simpa [iterMul15X] using hp
  | succ k ih =>
    simp only [iterMul15X]
    have h1 := length_mul15X_le ih
    omega

private theorem polyEval_eq_encode (R L : ℕ) (q : List ℕ) (hq : q.length ≤ L) :
    polyEval q R = _root_.Alias29.Radix.encode R L (coeffAt q) := by
  induction L generalizing q with
  | zero =>
    cases q with
    | nil => simp [polyEval, _root_.Alias29.Radix.encode]
    | cons c cs => simp at hq
  | succ L ih =>
    cases q with
    | nil => simp [polyEval, _root_.Alias29.Radix.encode, coeffAt]
    | cons c cs =>
      have hcs : cs.length ≤ L := by simpa using hq
      rw [_root_.Alias29.Radix.encode, Finset.sum_range_succ']
      have hsum :
          (∑ j ∈ Finset.range L, coeffAt (c :: cs) (j + 1) * R ^ (j + 1)) =
            R * _root_.Alias29.Radix.encode R L (coeffAt cs) := by
        rw [_root_.Alias29.Radix.encode, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [coeffAt, Nat.pow_succ]
        ring
      rw [hsum, ← ih cs hcs]
      simp [polyEval, coeffAt, Nat.add_comm]

private theorem unpack_eq_div_pow_mod (R z s : ℕ) :
    _root_.Alias29.Radix.unpack R z s = z / R ^ s % R := by
  induction s generalizing z with
  | zero => simp [_root_.Alias29.Radix.unpack]
  | succ s ih =>
    rw [_root_.Alias29.Radix.unpack, ih (z / R), Nat.div_div_eq_div_mul,
      Nat.mul_comm R (R ^ s), ← Nat.pow_succ]

private theorem broad_eq_radix_mul_coeff (u b k d : ℕ) (i : Bool) (tag s : ℕ)
    (hs : s < k + d + 1) :
    PairLite.broad u b k d 0 true i tag s =
      FastRows.radix b ^ (k + d + 1) *
        coeffAt (iterMul15X k (claimPoly (starts u b) d i tag)) s := by
  let r := iterMul15X k (claimPoly (starts u b) d i tag)
  let M := FastRows.radix b ^ (k + d + 1)
  let q := polyScale M r
  let B := PairLite.basis u b k d 0 true i tag
  have hr_len : r.length ≤ k + d + 1 := by
    have h := length_iterMul15X_le k (length_claimPoly_le (starts u b) d i tag)
    omega
  have hq_len : q.length ≤ k + d + 1 := by
    simpa [q, length_polyScale] using hr_len
  have hrun : ∀ X : ℕ, Bare.run (starts u b) k d 0 true X i tag = polyEval r X := by
    intro X
    simp [Bare.run, r, polyEval_iterMul15X, polyEval_claimPoly]
  have hbp : PairLite.blockPoly u b k d 0 true i tag = polyEval q B := by
    simp [PairLite.blockPoly, q, M, B, polyEval_scale, hrun B]
  have hB_gt : polySum q < B := by
    have hsum : polySum q = M * Bare.run (starts u b) k d 0 true 1 i tag := by
      rw [show polySum q = M * polySum r from polySum_scale M r, ← polyEval_one, hrun 1]
    have hle : M * Bare.run (starts u b) k d 0 true 1 i tag + 1 ≤ B := by
      unfold B PairLite.basis
      exact le_max_left _ _
    omega
  have hB_pos : 0 < B := by omega
  have ha : ∀ n < k + d + 1, coeffAt q n < B := fun n _ =>
    lt_of_le_of_lt (coeffAt_le_polySum q n) hB_gt
  unfold PairLite.broad
  change PairLite.blockPoly u b k d 0 true i tag / B ^ s % B = M * coeffAt r s
  rw [hbp, polyEval_eq_encode B (k + d + 1) q hq_len, ← unpack_eq_div_pow_mod,
    _root_.Alias29.Radix.extract B hB_pos (k + d + 1) (coeffAt q) ha s hs,
    coeffAt_polyScale]

private theorem polyDot_add_left (p1 p2 h : List ℕ) :
    polyDot (polyAdd p1 p2) h = polyDot p1 h + polyDot p2 h := by
  induction p1 generalizing p2 h with
  | nil => simp [polyAdd, polyDot]
  | cons a as ih =>
    cases p2 with
    | nil => simp [polyAdd, polyDot]
    | cons b bs =>
      cases h with
      | nil => simp [polyAdd, strictCons_eq, polyDot]
      | cons x xs =>
        simp only [polyAdd, strictCons_eq, polyDot, ih]
        ring

private theorem polyDot_add_right (p h1 h2 : List ℕ) :
    polyDot p (polyAdd h1 h2) = polyDot p h1 + polyDot p h2 := by
  induction p generalizing h1 h2 with
  | nil => simp [polyDot]
  | cons a as ih =>
    cases h1 with
    | nil => simp [polyAdd, polyDot]
    | cons b bs =>
      cases h2 with
      | nil => simp [polyAdd, polyDot]
      | cons c cs =>
        simp only [polyAdd, strictCons_eq, polyDot, ih]
        ring

private theorem polyDot_scale_left (k : ℕ) (p h : List ℕ) :
    polyDot (polyScale k p) h = k * polyDot p h := by
  induction p generalizing h with
  | nil => simp [polyScale, polyDot]
  | cons a as ih =>
    cases h with
    | nil => simp [polyScale, strictCons_eq, polyDot]
    | cons x xs =>
      simp only [polyScale, strictCons_eq, polyDot, ih]
      ring

private theorem polyDot_scale_right (p : List ℕ) (k : ℕ) (h : List ℕ) :
    polyDot p (polyScale k h) = k * polyDot p h := by
  induction p generalizing h with
  | nil => simp [polyDot]
  | cons a as ih =>
    cases h with
    | nil => simp [polyScale, polyDot]
    | cons x xs =>
      simp only [polyScale, strictCons_eq, polyDot, ih]
      ring

private theorem polyDot_cons_zero (p h : List ℕ) :
    polyDot (0 :: p) h = polyDot p h.tail := by
  cases h <;> cases p <;> simp [polyDot]

private theorem polyDot_mul15X (p h : List ℕ) :
    polyDot (mul15X p) h = polyDot p (stepH15 h) := by
  simp only [mul15X, stepH15, polyDot_add_left, polyDot_add_right, polyDot_scale_left,
    polyDot_scale_right, polyDot_cons_zero]

private theorem polyDot_iterMul15X (k : ℕ) (p h : List ℕ) :
    polyDot (iterMul15X k p) h = polyDot p (iterStepH15 k h) := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    simp only [iterMul15X, iterStepH15, forceList_eq, polyDot_mul15X, ih (stepH15 h)]

private theorem iterStepH15_succ_right (k : ℕ) (h : List ℕ) :
    stepH15 (iterStepH15 k h) = iterStepH15 (k + 1) h := by
  induction k generalizing h with
  | zero => simp [iterStepH15, forceList_eq]
  | succ k ih =>
    simp only [iterStepH15, forceList_eq]
    simpa only [iterStepH15, forceList_eq] using ih (stepH15 h)

private theorem polyDot_buildH0Aux (B : Rates) (f' tag : ℕ) :
    ∀ (N s0 : ℕ) (r : List ℕ), r.length ≤ N →
      polyDot r (buildH0Aux B f' tag N s0) =
        ∑ i ∈ Finset.range N, coeffAt r i * capGainAt B f' tag (s0 + i) := by
  intro N
  induction N with
  | zero =>
    intro s0 r hr
    cases r with
    | nil => simp [polyDot]
    | cons c cs => simp at hr
  | succ N ih =>
    intro s0 r hr
    cases r with
    | nil => simp [polyDot, coeffAt]
    | cons c cs =>
      have hcs : cs.length ≤ N := by simpa using hr
      rw [buildH0Aux, strictCons_eq, polyDot, ih (s0 + 1) cs hcs, Finset.sum_range_succ']
      simp only [coeffAt, Nat.add_zero]
      rw [Nat.add_comm _ (c * capGainAt B f' tag s0)]
      refine congrArg (c * capGainAt B f' tag s0 + ·) (Finset.sum_congr rfl fun i _ => ?_)
      rw [show s0 + (i + 1) = (s0 + 1) + i by omega]

private theorem sum_coeffAt_eq_polyDot_iterStepH15 (B : Rates) (f L tag start k d : ℕ)
    (i : Bool) (hkdL : k + d ≤ L) :
    (∑ s ∈ Finset.range (k + d + 1),
        coeffAt (iterMul15X k (claimPoly start d i tag)) s *
          capGainAt B (if f = 2 then 1 else f) tag s) =
      polyDot (claimPoly start d i tag) (iterStepH15 k (buildH0 B f L tag)) := by
  let r := iterMul15X k (claimPoly start d i tag)
  have hr_len : r.length ≤ k + d + 1 := by
    have h := length_iterMul15X_le k (length_claimPoly_le start d i tag)
    omega
  have hext :
      (∑ s ∈ Finset.range (k + d + 1),
          coeffAt r s * capGainAt B (if f = 2 then 1 else f) tag s) =
        ∑ s ∈ Finset.range (L + 1),
          coeffAt r s * capGainAt B (if f = 2 then 1 else f) tag s := by
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun s hs hnot => ?_
    have hge : k + d + 1 ≤ s := by
      simp only [Finset.mem_range] at hs hnot
      omega
    rw [coeffAt_eq_zero_of_length_le r s (le_trans hr_len hge), Nat.zero_mul]
  rw [hext, ← polyDot_iterMul15X, buildH0]
  symm
  simpa [Nat.zero_add] using
    polyDot_buildH0Aux B (if f = 2 then 1 else f) tag (L + 1) 0 r (by omega)

private theorem radix_pos (b : ℕ) : 0 < FastRows.radix b := by
  unfold FastRows.radix
  split_ifs <;> decide

private theorem roundUp_mul_right (x d M : ℕ) (hd : 0 < d) (hM : 0 < M) :
    PairLite.roundUp (x * M) (d * M) = PairLite.roundUp x d := by
  have hdm : 0 < d * M := Nat.mul_pos hd hM
  unfold PairLite.roundUp
  by_cases hx0 : x = 0
  · subst hx0
    simp only [Nat.zero_mul, Nat.zero_add]
    rw [Nat.div_eq_of_lt (Nat.sub_lt hdm (by omega)),
      Nat.div_eq_of_lt (Nat.sub_lt hd (by omega))]
  · have hx1 : 1 ≤ x := by omega
    let q := (x - 1) / d
    let r := (x - 1) % d
    have hr : r < d := Nat.mod_lt (x - 1) hd
    have hqr : d * q + r = x - 1 := Nat.div_add_mod (x - 1) d
    have h1 : x + d - 1 = r + d * (q + 1) := by
      have : r + d * (q + 1) = (d * q + r) + d := by ring
      omega
    have hrm_lt : r * M + (M - 1) < d * M := by
      have hmul : (r + 1) * M ≤ d * M := Nat.mul_le_mul_right M hr
      have : (r + 1) * M = r * M + M := by ring
      omega
    have h2 : x * M + d * M - 1 = (r * M + (M - 1)) + (d * M) * (q + 1) := by
      have hx_eq : d * q + r + 1 = x := by omega
      have hring : (r * M + M) + (d * M) * (q + 1) = (d * q + r + 1) * M + d * M := by ring
      rw [hx_eq] at hring
      omega
    rw [h1, h2, Nat.add_mul_div_left _ _ hd, Nat.add_mul_div_left _ _ hdm,
      Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hrm_lt]

private theorem kernel_fastCharge_def (u b : ℕ) (B : Rates) (w : Bool) (f k d : ℕ) :
    P2Kernel.fastCharge registered u b B w f k d = P2.fastCharge registered u b B w f k d := rfl

private theorem kernel_reducedGain_def (B : Rates) (f : ℕ) :
    P2Kernel.reducedGain B f = P2.reducedGain B f := rfl

private theorem scalarChargeAt_eq_sharedCharge (u b L maxD : ℕ) (B : Rates)
    (f k d : ℕ) (hd : d ≤ maxD) (hkdL : k + d ≤ L) :
    let powsT := uvPowsDesc (uvPoly (starts u b) true) maxD
    let powsF := uvPowsDesc (uvPoly (starts u b) false) maxD
    let i := decide (f = 2)
    scalarChargeAt u b B
      (claimPolyCached powsT powsF maxD (starts u b) d i 0)
      (claimPolyCached powsT powsF maxD (starts u b) d i 1)
      (claimPolyCached powsT powsF maxD (starts u b) d i 2)
      (iterStepH15 k (buildH0 B f L 0))
      (iterStepH15 k (buildH0 B f L 1))
      (iterStepH15 k (buildH0 B f L 2)) f k d =
    sharedCharge registered u b B true f k d := by
  dsimp only [scalarChargeAt]
  split_ifs with hlt
  · rfl
  · have hkd : 7 ≤ k + d := by omega
    rw [claimPolyCached_eq maxD (starts u b) d hd _ 0,
      claimPolyCached_eq maxD (starts u b) d hd _ 1,
      claimPolyCached_eq maxD (starts u b) d hd _ 2]
    rw [sharedChargeEq, kernel_fastCharge_def, P2.fastEq]
    unfold Tape.charge
    have hgain : Tape.gain B true f (k + d) 0 0 =
        P2Kernel.reducedGain B (if f = 2 then 1 else f) := by
      rw [← sharedGain B true f (k + d) 0 0, P2.reducedEq, kernel_reducedGain_def]
    rw [hgain, slabPayEq registered registered_ok, PairLite.paid,
      PairLite.contractedEq _ _ _ _ _ _ _ _ _ (by simp [PairLite.groups])]
    have hsum :
        (∑ s ∈ Finset.range (k + d + 1), ∑ a : Fin 3, ∑ o : Bool,
          PairLite.kernel registered u b k d 0 true (decide (f = 2)) o a.val s *
            P2Kernel.reducedGain B (if f = 2 then 1 else f) o a.val s) =
        (polyDot (claimPoly (starts u b) d (decide (f = 2)) 0) (iterStepH15 k (buildH0 B f L 0)) +
          polyDot (claimPoly (starts u b) d (decide (f = 2)) 1) (iterStepH15 k (buildH0 B f L 1)) +
          polyDot (claimPoly (starts u b) d (decide (f = 2)) 2) (iterStepH15 k (buildH0 B f L 2))) *
          FastRows.radix b ^ (k + d + 1) := by
      rw [← sum_coeffAt_eq_polyDot_iterStepH15 B f L 0 (starts u b) k d (decide (f = 2)) hkdL,
        ← sum_coeffAt_eq_polyDot_iterStepH15 B f L 1 (starts u b) k d (decide (f = 2)) hkdL,
        ← sum_coeffAt_eq_polyDot_iterStepH15 B f L 2 (starts u b) k d (decide (f = 2)) hkdL]
      rw [Nat.add_mul, Nat.add_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hs_lt : s < k + d + 1 := Finset.mem_range.mp hs
      simp only [PairLite.kernel, if_pos hkd, Fin.sum_univ_succ, Fin.sum_univ_zero,
        Fintype.sum_bool, Fin.val_succ, Fin.val_zero, capGainAt,
        broad_eq_radix_mul_coeff u b k d (decide (f = 2)) 0 s hs_lt,
        broad_eq_radix_mul_coeff u b k d (decide (f = 2)) 1 s hs_lt,
        broad_eq_radix_mul_coeff u b k d (decide (f = 2)) 2 s hs_lt]
      ring
    have hunit : PairLite.unit b (k + d) =
        (8 * 16 ^ (k + d + 1)) * FastRows.radix b ^ (k + d + 1) := by
      unfold PairLite.unit
      rw [Nat.mul_pow, ← Nat.mul_assoc]
    rw [hsum, hunit,
      roundUp_mul_right _ (8 * 16 ^ (k + d + 1)) (FastRows.radix b ^ (k + d + 1))
        (by positivity) (Nat.pow_pos (radix_pos b))]

private theorem sumBroadClaims_eq (u b L maxD : ℕ) (B : Rates) (f k n R M : ℕ) :
    ∀ (cnt d0 rem : ℕ),
      cnt ≤ rem →
      d0 + cnt ≤ maxD + 1 →
      k + d0 + cnt ≤ L + 1 →
      let powsT := uvPowsDesc (uvPoly (starts u b) true) maxD
      let powsF := uvPowsDesc (uvPoly (starts u b) false) maxD
      let i := decide (f = 2)
      sumBroadClaims u b B
        (iterStepH15 k (buildH0 B f L 0))
        (iterStepH15 k (buildH0 B f L 1))
        (iterStepH15 k (buildH0 B f L 2))
        f k n R cnt d0 (M / R ^ d0)
        (buildClaimsAux powsT powsF maxD (starts u b) i rem d0) =
      ∑ j ∈ Finset.range cnt,
        ((M / R ^ (d0 + j) % R) * sharedCharge registered u b B true f k (d0 + j)) *
          2048 ^ (n - (d0 + j)) := by
  intro cnt
  induction cnt with
  | zero =>
    intro d0 rem _ _ _
    simp [sumBroadClaims]
  | succ cnt ih =>
    intro d0 rem hrem hmax hL
    cases rem with
    | zero => omega
    | succ rem =>
      dsimp only
      rw [buildClaimsAux, forceList_eq, forceList_eq, forceList_eq, strictTripleCons_eq,
        sumBroadClaims]
      have hdiv : M / R ^ d0 / R = M / R ^ (d0 + 1) := by
        rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      have hch := scalarChargeAt_eq_sharedCharge u b L maxD B f k d0 (by omega) (by omega)
      dsimp only at hch
      have hterm :
          (if M / R ^ d0 % R = 0 then 0
           else (M / R ^ d0 % R) *
             scalarChargeAt u b B
               (claimPolyCached (uvPowsDesc (uvPoly (starts u b) true) maxD)
                 (uvPowsDesc (uvPoly (starts u b) false) maxD) maxD (starts u b) d0
                 (decide (f = 2)) 0)
               (claimPolyCached (uvPowsDesc (uvPoly (starts u b) true) maxD)
                 (uvPowsDesc (uvPoly (starts u b) false) maxD) maxD (starts u b) d0
                 (decide (f = 2)) 1)
               (claimPolyCached (uvPowsDesc (uvPoly (starts u b) true) maxD)
                 (uvPowsDesc (uvPoly (starts u b) false) maxD) maxD (starts u b) d0
                 (decide (f = 2)) 2)
               (iterStepH15 k (buildH0 B f L 0))
               (iterStepH15 k (buildH0 B f L 1))
               (iterStepH15 k (buildH0 B f L 2)) f k d0) =
          (M / R ^ d0 % R) * sharedCharge registered u b B true f k d0 := by
        split_ifs with hw
        · simp [hw]
        · rw [hch]
      rw [hterm, hdiv, ih (d0 + 1) rem (by omega) (by omega) (by omega), Finset.sum_range_succ']
      have htail :
          (∑ j ∈ Finset.range cnt,
            ((M / R ^ (d0 + 1 + j) % R) * sharedCharge registered u b B true f k (d0 + 1 + j)) *
              2048 ^ (n - (d0 + 1 + j))) =
          (∑ j ∈ Finset.range cnt,
            ((M / R ^ (d0 + (j + 1)) % R) * sharedCharge registered u b B true f k (d0 + (j + 1))) *
              2048 ^ (n - (d0 + (j + 1)))) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [show d0 + 1 + j = d0 + (j + 1) by omega]
      rw [htail]
      simp only [Nat.add_zero]
      exact Nat.add_comm _ _

private theorem scalarBroadAt_eq_sharedBroad (u b q L maxD : ℕ) (B : Rates) (f k : ℕ)
    (hmax : q - k ≤ maxD) (hL : max q k ≤ L) :
    let st := starts u b
    let i := decide (f = 2)
    let powsT := uvPowsDesc (uvPoly st true) maxD
    let powsF := uvPowsDesc (uvPoly st false) maxD
    let claims := buildClaimsAux powsT powsF maxD st i (maxD + 1) 0
    scalarBroadAt u b q B claims
      (iterStepH15 k (buildH0 B f L 0))
      (iterStepH15 k (buildH0 B f L 1))
      (iterStepH15 k (buildH0 B f L 2)) f k =
    sharedBroad u b q B f k := by
  dsimp only [scalarBroadAt, sharedBroad]
  rw [canonValue, canonValue]
  unfold Tape.bottom
  rw [PairLite.seriesAcc]
  have hsum := sumBroadClaims_eq u b L maxD B f k (q - k)
    (1 + broadMass (q - k) 1 1) (broadMass (q - k) (1 + broadMass (q - k) 1 1) 0)
    (q - k + 1) 0 (maxD + 1) (by omega) (by omega) (by omega)
  dsimp only at hsum
  simp only [Nat.pow_zero, Nat.div_one, Nat.zero_add] at hsum
  rw [hsum]

theorem scalarBroad_eq_sharedBroad (u b q : ℕ) (B : Rates) :
    scalarBroad u b q B = sharedBroad u b q B := by
  funext f k
  unfold scalarBroad
  dsimp only
  rw [forceList_eq, forceList_eq, forceList_eq]
  exact scalarBroadAt_eq_sharedBroad u b q (max q k) (q - k) B f k le_rfl le_rfl

theorem scalarBroad_eq_fastBroad (u b q : ℕ) (B : Rates) :
    scalarBroad u b q B = fastBroad u b q B :=
  (scalarBroad_eq_sharedBroad u b q B).trans (sharedBroadEq u b q B)

private theorem list_range_all_succ (P : ℕ → Bool) (c k : ℕ) :
    (List.range (c + 1)).all (fun i => P (k + i)) =
      (P k && (List.range c).all (fun i => P ((k + 1) + i))) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true]
  constructor
  · intro h
    refine ⟨?_, fun i hi => ?_⟩
    · simpa using h 0 (List.mem_range.mpr (by omega))
    · have hi' : i + 1 < c + 1 := by
        have := List.mem_range.mp hi
        omega
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using h (i + 1) (List.mem_range.mpr hi')
  · rintro ⟨h0, hrest⟩ i hi
    have hi_lt := List.mem_range.mp hi
    cases i with
    | zero => simpa using h0
    | succ j =>
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using
        hrest j (List.mem_range.mpr (by omega))

private theorem scalarRunHitLoop_eq (u b q L maxD : ℕ) (B : Rates) (z f : ℕ) :
    ∀ (cnt k : ℕ),
      (∀ idx < cnt, q - (k + idx) ≤ maxD ∧ max q (k + idx) ≤ L) →
      let st := starts u b
      let i := decide (f = 2)
      let powsT := uvPowsDesc (uvPoly st true) maxD
      let powsF := uvPowsDesc (uvPoly st false) maxD
      let claims := buildClaimsAux powsT powsF maxD st i (maxD + 1) 0
      scalarRunHitLoop u b q B claims z f cnt k
        (iterStepH15 k (buildH0 B f L 0))
        (iterStepH15 k (buildH0 B f L 1))
        (iterStepH15 k (buildH0 B f L 2)) =
      (List.range cnt).all (fun idx =>
        decide (sharedBroad u b q B f (k + idx) = read z f (k + idx))) := by
  intro cnt
  induction cnt with
  | zero =>
    intro k _
    rfl
  | succ cnt ih =>
    intro k hbounds
    dsimp only
    rw [list_range_all_succ (fun j => decide (sharedBroad u b q B f j = read z f j)) cnt k]
    have hk0 := hbounds 0 (by omega)
    have hhead := scalarBroadAt_eq_sharedBroad u b q L maxD B f k
      (by simpa using hk0.1) (by simpa using hk0.2)
    dsimp only at hhead
    cases cnt with
    | zero =>
      simp [scalarRunHitLoop, hhead]
    | succ rem =>
      rw [scalarRunHitLoop]
      simp only [forceList_eq, iterStepH15_succ_right, hhead]
      congr 1
      exact ih (k + 1) fun idx hidx => by
        have h := hbounds (idx + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 idx] using h

theorem scalarRunHit_eq_runHit (u b q : ℕ) (B : Rates) (z lo n f : ℕ) :
    scalarRunHit u b q B z lo n f = runHit (sharedBroad u b q B) z lo n f := by
  unfold scalarRunHit runHit
  split_ifs with hn
  · subst hn
    rfl
  · dsimp only
    rw [forceList_eq, forceList_eq, forceList_eq]
    exact scalarRunHitLoop_eq u b q (max q (lo + n - 1)) (q - lo) B z f n lo
      (fun idx hidx => ⟨by omega, by omega⟩)

theorem runHit_of_scalarRunHit {u b q : ℕ} {B : Rates} {stage : Wide}
    (hstage : stage = sharedBroad u b q B) {z lo n f : ℕ}
    (h : scalarRunHit u b q B z lo n f = true) :
    runHit stage z lo n f = true := by
  rw [hstage, ← scalarRunHit_eq_runHit]
  exact h

#print axioms scalarBroad_eq_sharedBroad
#print axioms scalarBroad_eq_fastBroad
#print axioms scalarRunHit_eq_runHit
#print axioms runHit_of_scalarRunHit

end Alias29.PairLite.Tape.P2Kernel
