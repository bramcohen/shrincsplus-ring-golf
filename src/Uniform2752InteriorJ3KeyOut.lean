import Uniform2752InteriorJ3Partial
import Uniform2752InteriorJ3Inc

/-! One key alone, for the group ceilings of InteriorGroupCeil2752 (option (b))
and the output contract of InteriorLongSum2752. `keyAlone_le`: the run of the single
key `(M, eta)` from a zero accumulator bounds its summand in every lane.
`entL`/`runL` take a literal gap list `gl` (equal to `gapList M eta` by
hypothesis) and the incremental profiles. `keyOK` checks every lane of one `i`
against `D i * 2^150 * t` with `t` a 64-bit digit of a literal word, and
`keyOK_spec` turns a passing check into `summand ≤ D i * 2^150 * t`. -/

namespace Uniform2752InteriorJ3
open Uniform2752InteriorBandSieveUpperRef Uniform2752InteriorBandSieveBinsRef
open Uniform2752InteriorBandSieveShortRef Uniform2752InteriorBandSieveRef
open Uniform2752InteriorBandSievePacked Uniform2752InteriorBandSieveBinsTab
open Uniform2752InteriorBandSieveBinsLookup

/-- The zero accumulator of `i`. -/
def zeroAcc (i : Nat) : List (List Nat) := List.replicate 21 (List.replicate (CUT + 1 - min i CUT) 0)

/-- Lane `idx` of row `jj` of column `col`. -/
def laneOf (W : Nat) (out : List (List Nat)) (col jj idx : Nat) : Nat :=
  ((out.getD col []).getD jj 0 / 2 ^ (W * idx)) % 2 ^ W

theorem keyAlone_le (W V : Nat) (hW : 1 < W) (hV : V + 1 ≤ W) (menu R : List Nat) (hR : ∀ r ∈ R, r < 61)
    (q : Nat) (caps : List Nat) (i : Nat) (hi : i < 34) (M e : Nat) (hM : M < 34) (he : e < 3)
    (out : List (List Nat)) (h : runKeys W V menu R q (caps.getD 0 0) i [(M, e)] (zeroAcc i) = some out)
    (col : Nat) (hcol : col < 21) (hc : 2 ^ V * cnt i col [(M, e)] < 2 ^ W) (idx : Nat) (hidx : idx < R.length)
    (jj : Nat) (hj : jj < CUT + 1 - min i CUT) :
    summand q (R.getD idx 0) caps i jj col M e ≤ laneOf W out col jj idx := by
  have hk : ∀ k ∈ [(M, e)], k.1 < 34 ∧ k.2 < 3 := by
    intro k hk
    simp only [List.mem_singleton] at hk
    subst hk
    exact ⟨hM, he⟩
  obtain ⟨T, hT, h1, h2⟩ := runKeys_spec W V hW hV menu R hR q caps i hi [(M, e)] hk _ out _
    (accPacks_zero W _ R) h
  have hfit : Fits W (R.map fun r => T r col jj) := by
    intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨r, hr', rfl⟩ := hx
    have := h2 r hr' col jj hj
    omega
  unfold laneOf
  rw [hT.rows col hcol jj hj, pk_lane W _ hfit idx]
  have := h1 (R.getD idx 0) col jj hcol
  have e1 : (List.map (fun r => T r col jj) R).getD idx 0 = T (R.getD idx 0) col jj := by
    rw [List.getD_eq_getElem _ _ (by simpa using hidx), List.getElem_map, List.getD_eq_getElem _ _ hidx]
  rw [e1]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
  omega

/-- `keyGaps` with a literal gap list. -/
def kgL (gl : List Nat) (q caps0 m eta' : Nat) : List Nat :=
  if q < m then [] else
  gl.reverse.filter fun g => !(decide (m ≤ MAXM ∧ g ≤ MAXG)) && decide (Feas q m (demand caps0 g eta'))

def entL (W V : Nat) (menu R : List Nat) (q caps0 i m eta' : Nat) (gl : List Nat) :
    Option (List (Nat × List Nat)) :=
  seqE ((kgL gl q caps0 m eta').map fun g =>
    (g, profVecI W V menu R (pk W (List.replicate R.length 1)) q i m g (demand caps0 g eta') (R.map (falling · m))))

theorem entL_eq (W V : Nat) (menu R : List Nat) (q caps0 i m eta' : Nat) (gl : List Nat)
    (hgl : gl = gapList m eta') : entL W V menu R q caps0 i m eta' gl = entriesP W V menu R q caps0 i m eta' := by
  subst hgl
  unfold entL entriesP
  simp only [profVecI_eq]
  rfl

def runL (W V : Nat) (menu R : List Nat) (q caps0 i m eta' : Nat) (gl : List Nat)
    (rows : List (Nat × List (Nat × Nat))) : Option (List (List Nat)) :=
  match entL W V menu R q caps0 i m eta' gl with
  | some full => some (keyStep W R.length (CUT + 1 - min i CUT) i rows full (zeroAcc i))
  | none => none

theorem runL_eq (W V : Nat) (menu R : List Nat) (q caps0 i m eta' : Nat) (gl : List Nat)
    (hgl : gl = gapList m eta') :
    runL W V menu R q caps0 i m eta' gl (keyRows (binsD i) m eta') = runKeys W V menu R q caps0 i [(m, eta')] (zeroAcc i) := by
  unfold runL runKeys
  rw [entL_eq W V menu R q caps0 i m eta' gl hgl]
  cases entriesP W V menu R q caps0 i m eta' with
  | none => rfl
  | some full => rfl

/-- The coarse unit `2^150` and the divisor `91 * 26^i`. -/
def UC : Nat := 2 ^ 150
def DI (i : Nat) : Nat := 91 * 26 ^ i

/-- Digit `idx` of the literal word of `(col, h)`. -/
def digit (Wd : List (List Nat)) (col h idx : Nat) : Nat := (((Wd.getD col []).getD h 0) >>> (64 * idx)) % 2 ^ 64

/-- All runs of a list of `i`, failing if one fails. -/
def forceAll {α : Type} (f : Nat → Option α) : List Nat → Option (List α)
  | [] => some []
  | i :: is =>
    match f i with
    | none => none
    | some a =>
      match forceAll f is with
      | none => none
      | some r => some (a :: r)

theorem forceAll_spec {α : Type} (f : Nat → Option α) (d : α) :
    ∀ (l : List Nat) (outs : List α), forceAll f l = some outs →
      ∀ j < l.length, f (l.getD j 0) = some (outs.getD j d) := by
  intro l
  induction l with
  | nil => intro _ _ j hj; simp at hj
  | cons i is ih =>
    intro outs h j hj
    unfold forceAll at h
    cases hf : f i with
    | none => rw [hf] at h; simp at h
    | some a =>
      rw [hf] at h
      cases hr : forceAll f is with
      | none => rw [hr] at h; simp at h
      | some r =>
        rw [hr] at h
        simp only [Option.some.injEq] at h
        subst h
        cases j with
        | zero => simpa using hf
        | succ j =>
          have := ih r hr j (by simpa using hj)
          simpa using this

/-- The loads' `i` range of `mainH`. -/
def iRange (q : Nat) : List Nat := List.range (1 + min q 33)

/-- The digit sum over `i` at `(col, h, idx)` of the runs. -/
def sumAt (W q : Nat) (outs : List (List (List Nat))) (col h idx : Nat) : Nat :=
  ((iRange q).map fun i => if min i CUT ≤ h then
    ceildiv (laneOf W (outs.getD i []) col (h - min i CUT) idx) (DI i * UC) else 0).sum

def cntOf (rows : List (Nat × List (Nat × Nat))) (col : Nat) : Nat := (rows.map fun x => cntSum col x.2).sum

/-- The check of one key over all `i`: every run succeeds, every count bound
passes, and every digit sum is at most the literal digit. -/
def keyAll (W V : Nat) (menu R : List Nat) (q caps0 m eta' : Nat) (gl : List Nat)
    (rowsOf : Nat → List (Nat × List (Nat × Nat))) (Wd : List (List Nat)) : Bool :=
  match forceAll (fun i => runL W V menu R q caps0 i m eta' gl (rowsOf i)) (iRange q) with
  | none => false
  | some outs =>
    (iRange q).all (fun i => (List.range 21).all fun col => decide (2 ^ V * cntOf (rowsOf i) col < 2 ^ W)) &&
    (List.range 21).all fun col => (List.range (CUT + 1)).all fun h => (List.range R.length).all fun idx =>
      decide (sumAt W q outs col h idx ≤ digit Wd col h idx)

theorem ceildiv_mono {a b : Nat} (d : Nat) (h : a ≤ b) : ceildiv a d ≤ ceildiv b d := by
  unfold ceildiv
  exact Nat.div_le_div_right (by omega)

/-- The summand bound of one key: the sum over `i` of the ceilings of its
summands at `D i * 2^150` is at most the literal digit. -/
theorem keyAll_spec (W V : Nat) (hW : 1 < W) (hV : V + 1 ≤ W) (menu R : List Nat) (hR : ∀ r ∈ R, r < 61)
    (q : Nat) (caps : List Nat) (m eta' : Nat) (hm : m < 34) (he : eta' < 3)
    (gl : List Nat) (hgl : gl = gapList m eta') (Wd : List (List Nat))
    (hok : keyAll W V menu R q (caps.getD 0 0) m eta' gl (fun i => keyRows (binsD i) m eta') Wd = true)
    (col : Nat) (hcol : col < 21) (h : Nat) (hh : h < CUT + 1) (idx : Nat) (hidx : idx < R.length) :
    ((iRange q).map fun i => if min i CUT ≤ h then
      ceildiv (summand q (R.getD idx 0) caps i (h - min i CUT) col m eta') (DI i * UC) else 0).sum ≤
      digit Wd col h idx := by
  unfold keyAll at hok
  cases hrun : forceAll (fun i => runL W V menu R q (caps.getD 0 0) i m eta' gl (keyRows (binsD i) m eta'))
      (iRange q) with
  | none => rw [hrun] at hok; exact absurd hok (by simp)
  | some outs =>
    rw [hrun] at hok
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at hok
    obtain ⟨hc, hl⟩ := hok
    refine le_trans (sum_map_le _ _ (iRange q) ?_) (hl col hcol h hh idx hidx)
    intro i hi
    have hi' : i < 1 + min q 33 := List.mem_range.mp hi
    split_ifs with hmin
    · apply ceildiv_mono
      have hr := forceAll_spec _ [] (iRange q) outs hrun i (by simpa [iRange] using hi')
      have e : (iRange q).getD i 0 = i := by
        rw [iRange, List.getD_eq_getElem _ _ (by simpa using hi'), List.getElem_range]
      rw [e, runL_eq W V menu R q _ i m eta' gl hgl] at hr
      have hc' : 2 ^ V * cnt i col [(m, eta')] < 2 ^ W := by
        have := hc i hi col hcol
        unfold cnt
        simpa [cntOf] using this
      exact keyAlone_le W V hW hV menu R hR q caps i (by omega) m eta' hm he _ hr col hcol hc' idx hidx
        (h - min i CUT) (by unfold CUT at *; omega)
    · exact Nat.le_refl 0

/-! A faster form of the same check: one count bound per `i` (the total count)
and the sum over `i` accumulated structurally, `fastAcc_get`: its entries are
`sumAt`. -/

def totOf (rows : List (Nat × List (Nat × Nat))) : Nat := (rows.map fun x => (x.2.map (·.2)).sum).sum

theorem cntSum_le (col : Nat) (ser : List (Nat × Nat)) : cntSum col ser ≤ (ser.map (·.2)).sum := by
  induction ser with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    unfold cntSum at *
    rw [List.filter_cons]
    split <;> simp only [List.map_cons, List.sum_cons] <;> omega

theorem cntOf_le (rows : List (Nat × List (Nat × Nat))) (col : Nat) : cntOf rows col ≤ totOf rows :=
  sum_map_le _ _ rows fun x _ => cntSum_le col x.2

theorem zr_getD {α β : Type} (f : α → Nat → β) (l : List α) (n k : Nat) (d : β) (e : α)
    (hl : k < l.length) (hn : k < n) : (List.zipWith f l (List.range n)).getD k d = f (l.getD k e) k := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getElem?_range hn,
    List.getElem?_eq_getElem hl]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl]

/-- The term of `i` at `(col, h, idx)`. -/
def termAt (W : Nat) (i : Nat) (out : List (List Nat)) (col h idx : Nat) : Nat :=
  if min i CUT ≤ h then ceildiv (laneOf W out col (h - min i CUT) idx) (DI i * UC) else 0

def accStep (W NL : Nat) (acc : List (List (List Nat))) (i : Nat) (out : List (List Nat)) :
    List (List (List Nat)) :=
  List.zipWith (fun accC col => List.zipWith (fun row h => List.zipWith (fun x idx => x + termAt W i out col h idx)
    row (List.range NL)) accC (List.range (CUT + 1))) acc (List.range 21)

/-- 21 columns of `CUT + 1` rows of `NL` entries. -/
def Shaped (NL : Nat) (acc : List (List (List Nat))) : Prop :=
  acc.length = 21 ∧ ∀ col < 21, (acc.getD col []).length = CUT + 1 ∧
    ∀ h < CUT + 1, ((acc.getD col []).getD h []).length = NL

theorem accStep_get (W NL : Nat) (acc : List (List (List Nat))) (hA : Shaped NL acc) (i : Nat)
    (out : List (List Nat)) (col h idx : Nat) (hc : col < 21) (hh : h < CUT + 1) (hi : idx < NL) :
    (((accStep W NL acc i out).getD col []).getD h []).getD idx 0 =
      ((acc.getD col []).getD h []).getD idx 0 + termAt W i out col h idx := by
  obtain ⟨h1, h2⟩ := hA
  obtain ⟨h3, h4⟩ := h2 col hc
  unfold accStep
  rw [zr_getD _ _ _ _ _ [] (by omega) hc, zr_getD _ _ _ _ _ [] (by omega) hh,
    zr_getD _ _ _ _ _ 0 (by rw [h4 h hh]; exact hi) hi]

theorem accStep_shaped (W NL : Nat) (acc : List (List (List Nat))) (hA : Shaped NL acc) (i : Nat)
    (out : List (List Nat)) : Shaped NL (accStep W NL acc i out) := by
  obtain ⟨h1, h2⟩ := hA
  refine ⟨by simp [accStep, h1], fun col hc => ?_⟩
  obtain ⟨h3, h4⟩ := h2 col hc
  unfold accStep
  rw [zr_getD _ _ _ _ _ [] (by omega) hc]
  refine ⟨by simp only [List.length_zipWith, List.length_range, h3, Nat.min_self], fun h hh => ?_⟩
  rw [zr_getD _ _ _ _ _ [] (by omega) hh]
  simp only [List.length_zipWith, List.length_range, h4 h hh, Nat.min_self]

theorem rep_getD {α : Type} (n k : Nat) (a d : α) (h : k < n) : (List.replicate n a).getD k d = a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos h]
  rfl

def accZero (NL : Nat) : List (List (List Nat)) := List.replicate 21 (List.replicate (CUT + 1) (List.replicate NL 0))

theorem accZero_shaped (NL : Nat) : Shaped NL (accZero NL) := by
  refine ⟨List.length_replicate, fun col hc => ?_⟩
  unfold accZero
  rw [rep_getD _ _ _ _ hc]
  refine ⟨List.length_replicate, fun h hh => ?_⟩
  rw [rep_getD _ _ _ _ hh]
  exact List.length_replicate

theorem accZero_get (NL col h idx : Nat) (hc : col < 21) (hh : h < CUT + 1) (hi : idx < NL) :
    (((accZero NL).getD col []).getD h []).getD idx 0 = 0 := by
  unfold accZero
  rw [rep_getD _ _ _ _ hc, rep_getD _ _ _ _ hh, rep_getD _ _ _ _ hi]

def fastAcc (W NL : Nat) (L : List Nat) (outs : List (List (List Nat))) (acc : List (List (List Nat))) :
    List (List (List Nat)) :=
  L.foldl (fun a i => accStep W NL a i (outs.getD i [])) acc

theorem fastAcc_get (W NL : Nat) (outs : List (List (List Nat))) (col h idx : Nat) (hc : col < 21)
    (hh : h < CUT + 1) (hi : idx < NL) : ∀ (L : List Nat) (acc : List (List (List Nat))), Shaped NL acc →
    (((fastAcc W NL L outs acc).getD col []).getD h []).getD idx 0 =
      ((acc.getD col []).getD h []).getD idx 0 + (L.map fun i => termAt W i (outs.getD i []) col h idx).sum := by
  intro L
  induction L with
  | nil => intro acc _; simp [fastAcc]
  | cons i L ih =>
    intro acc hA
    have e : fastAcc W NL (i :: L) outs acc = fastAcc W NL L outs (accStep W NL acc i (outs.getD i [])) := rfl
    rw [e, ih _ (accStep_shaped W NL acc hA i _), accStep_get W NL acc hA i _ col h idx hc hh hi]
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The faster check of one key over all `i`. -/
def keyFast (W V : Nat) (menu R : List Nat) (q caps0 m eta' : Nat) (gl : List Nat)
    (rowsOf : Nat → List (Nat × List (Nat × Nat))) (Wd : List (List Nat)) : Bool :=
  match forceAll (fun i => runL W V menu R q caps0 i m eta' gl (rowsOf i)) (iRange q) with
  | none => false
  | some outs =>
    (iRange q).all (fun i => decide (2 ^ V * totOf (rowsOf i) < 2 ^ W)) &&
    let F := fastAcc W R.length (iRange q) outs (accZero R.length)
    (List.range 21).all fun col => (List.range (CUT + 1)).all fun h => (List.range R.length).all fun idx =>
      decide ((((F.getD col []).getD h []).getD idx 0) ≤ digit Wd col h idx)

theorem keyFast_keyAll (W V : Nat) (menu R : List Nat) (q caps0 m eta' : Nat) (gl : List Nat)
    (rowsOf : Nat → List (Nat × List (Nat × Nat))) (Wd : List (List Nat))
    (h : keyFast W V menu R q caps0 m eta' gl rowsOf Wd = true) :
    keyAll W V menu R q caps0 m eta' gl rowsOf Wd = true := by
  unfold keyFast at h
  unfold keyAll
  cases hrun : forceAll (fun i => runL W V menu R q caps0 i m eta' gl (rowsOf i)) (iRange q) with
  | none => rw [hrun] at h; exact h
  | some outs =>
    rw [hrun] at h
    dsimp only at h ⊢
    simp only [List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
    obtain ⟨hc, hl⟩ := h
    refine ⟨fun i hi col _ => lt_of_le_of_lt (Nat.mul_le_mul_left _ (cntOf_le _ col)) (hc i hi), ?_⟩
    intro col hcol hh hhh idx hidx
    have := hl col hcol hh hhh idx hidx
    rw [fastAcc_get W R.length outs col hh idx hcol hhh hidx _ _ (accZero_shaped _),
      accZero_get _ col hh idx hcol hhh hidx, Nat.zero_add] at this
    exact this

end Uniform2752InteriorJ3
