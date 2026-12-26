import Uniform2752FinalPGuardHistReplay
import Alias29ContactsRebate

/-! The guard-coverage histograms are the per-cell guard fraction laws (links L1, L2, L3).

`Uniform2752FinalPGuardHistReplay` certifies the packed histograms `hist10Pack` and `histPairPack`
by kernel replay of `hist10Block` and `histPairBlock`, which are sums of atoms `atom10 / atom20 /
atom11` of the reduced counts `g0 .. g10`.  This module connects them to the guard fraction of the
physical cell laws of Alias29ContactsRebate (the laws behind `firstCond` / `secondCond`):

* the lone law `draws (fun _ : Unit => fill 0 1 0)` (cell `(1, 0)`: one centered helper);
* `draws (posPair false)` (cell `(2, 0)`: two centered helpers);
* `draws (posPair true)` (cell `(1, 1)`: one centered helper and one side helper at an offset
  in `shifts`, each with weight 1/6).

L1 (pairs).  `directionalF f` is `directional` with any `f : ℕ → ℕ` in place of `rebate`;
`subtotalF0 .. subtotalF6` are `subtotal0 .. subtotal6` for any `f` (same `t000 .. t633` lemmas,
same `simp; ring`).  `histUnpackTerm` reads each `histPairTerm` as weights times directional atoms,
`histTable` / `histOriented` are the histogram forms of `table` / `oriented`, and `directionsF` is
`directions` for any `f`.  So `histPairPack` is the sum over column pairs of `atom20 (countBoth ..)`
at offset 0 plus the sum over `d ∈ shifts` of `atom11 (countBoth ..)` at offset `d`
(`pairPack_sum`).

L2 (lone).  `countBoth (orient 0 u v a) (orient 0 u v a) = g0 a a` for all four orientations
(`diagonal`, from the diagonal lemmas `t000`, `t011`, `t022`, `t033`).  With it, `hist10Pack` is the
sum over columns of `atom10 (countBoth (realize 0 i) (realize 0 i))` (`lonePack_sum`).

Digits.  `digit_extract`: if `n = Σ_{k<K} D k * B^k` with every digit below `B`, then
`n / B^j % B` is `D j` (or `0` past `K`).  Every count is at most 1020 (`countLe`).  The digits
are bounded by the number of terms: 1020 for the lone pack, and 1020² + 6·1020² < 2^24 for the
pair pack (`pairDigit_lt`).  So `hist10Count x`, `hist20Count x` and `hist11Count x` are exactly the
numbers of columns, centered column pairs (`cnt0`) and (offset, column pair) triples (`cntS`) with
count `x`.  These are `hist10Count_eq`, `hist20Count_eq` and `hist11Count_eq`, against
`guardLoneCount`, `guardCenterCount` and `guardSideCount`.

L3.  `passBoth`: the guard fraction of an end pair is `countBoth a b / 1020`.  `pairLaw` is
`deltaFormula` with any `φ : ℚ → ℚ` in place of `delta`, and `loneLaw` is its one-helper form.
So for every `φ : ℚ → ℚ` (`cell10_law`, `cell20_law`, `cell11_law`):
  E[φ(fraction)] under the cell law = (Σ_{x < N} histCount x · φ(x/1020)) / total,
with `(N, total)` = `(5, 1020)`, `(314, 1040400)`, `(314, 6242400)`; the bins past `N` are empty
(`hist10Count_high`, `histPair_high`; `fiber_trunc` does the regrouping).  The moments are the case `φ = (·)^d` (`cell10_moment`,
`cell20_moment`, `cell11_moment`); a fee is any other `φ`.

Not here: the convolution of the cell fees with `arrivals / 79872^(n+h)` and its comparison with
`guard_fee_inputs` (A42:105), which is being restated.  Hypotheses: none; every statement is
unconditional. -/
set_option autoImplicit false

namespace Short2755.Primary.RootGame.Alias29.FastPairs
open PhysicalRanks Contacts Contacts.Masks Finset
open scoped Classical
noncomputable section
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option exponentiation.threshold 20000

/-! ### L1: the directional sums for any `f` -/

def directionalF (f : ℕ → ℕ) (x : Site) (a b : GuardWord) : ℕ :=
  ∑ u : Bool, ∑ v : Bool, ∑ y : Bool, ∑ z : Bool,
    f (countBoth (orient 0 u v a) (orient x y z b))

theorem subtotalF0 (f : ℕ → ℕ) (a b : GuardWord) :
    directionalF f 0 a b = 4 * f (g0 a.a a.b a.c b.a b.b b.c) + 4 * f (g1 a.a a.b a.c b.a b.b b.c) + 8 * f (g2 a.a a.b a.c b.a b.b b.c) := by
  simp only [directionalF,Fintype.sum_bool,t000,t001,t002,t003,t010,t011,t012,t013,t020,t021,t022,t023,t030,t031,t032,t033]
  ring

theorem subtotalF1 (f : ℕ → ℕ) (a b : GuardWord) :
    directionalF f 1536 a b = 12 * f (g3 a.a a.b a.c b.a b.b b.c) + 1 * f (g4 a.a a.b a.c b.a b.b b.c) + 1 * f (g5 a.a a.b a.c b.a b.b b.c) + 1 * f (g6 a.a a.b a.c b.a b.b b.c) + 1 * f (g7 a.a a.b a.c b.a b.b b.c) := by
  simp only [directionalF,Fintype.sum_bool,t100,t101,t102,t103,t110,t111,t112,t113,t120,t121,t122,t123,t130,t131,t132,t133]
  ring

theorem subtotalF2 (f : ℕ → ℕ) (a b : GuardWord) :
    directionalF f 1024 a b = 4 * f (g3 a.a a.b a.c b.a b.b b.c) + 2 * f (g8 a.a a.b a.c b.a b.b b.c) + 2 * f (g9 a.a a.b a.c b.a b.b b.c) + 4 * f (g10 a.a a.b a.c b.a b.b b.c) + 4 * f (g2 a.a a.b a.c b.a b.b b.c) := by
  simp only [directionalF,Fintype.sum_bool,t200,t201,t202,t203,t210,t211,t212,t213,t220,t221,t222,t223,t230,t231,t232,t233]
  ring

theorem subtotalF3 (f : ℕ → ℕ) (a b : GuardWord) :
    directionalF f 512 a b = 3 * f (g4 a.a a.b a.c b.a b.b b.c) + 3 * f (g5 a.a a.b a.c b.a b.b b.c) + 3 * f (g7 a.a a.b a.c b.a b.b b.c) + 3 * f (g6 a.a a.b a.c b.a b.b b.c) + 4 * f (g3 a.a a.b a.c b.a b.b b.c) := by
  simp only [directionalF,Fintype.sum_bool,t300,t301,t302,t303,t310,t311,t312,t313,t320,t321,t322,t323,t330,t331,t332,t333]
  ring

theorem subtotalF4 (f : ℕ → ℕ) (a b : GuardWord) :
    directionalF f 1537 a b = 3 * f (g7 a.a a.b a.c b.a b.b b.c) + 3 * f (g6 a.a a.b a.c b.a b.b b.c) + 4 * f (g3 a.a a.b a.c b.a b.b b.c) + 3 * f (g5 a.a a.b a.c b.a b.b b.c) + 3 * f (g4 a.a a.b a.c b.a b.b b.c) := by
  simp only [directionalF,Fintype.sum_bool,t400,t401,t402,t403,t410,t411,t412,t413,t420,t421,t422,t423,t430,t431,t432,t433]
  ring

theorem subtotalF5 (f : ℕ → ℕ) (a b : GuardWord) :
    directionalF f 1025 a b = 4 * f (g2 a.a a.b a.c b.a b.b b.c) + 4 * f (g10 a.a a.b a.c b.a b.b b.c) + 2 * f (g8 a.a a.b a.c b.a b.b b.c) + 2 * f (g9 a.a a.b a.c b.a b.b b.c) + 4 * f (g3 a.a a.b a.c b.a b.b b.c) := by
  simp only [directionalF,Fintype.sum_bool,t500,t501,t502,t503,t510,t511,t512,t513,t520,t521,t522,t523,t530,t531,t532,t533]
  ring

theorem subtotalF6 (f : ℕ → ℕ) (a b : GuardWord) :
    directionalF f 513 a b = 12 * f (g3 a.a a.b a.c b.a b.b b.c) + 1 * f (g7 a.a a.b a.c b.a b.b b.c) + 1 * f (g6 a.a a.b a.c b.a b.b b.c) + 1 * f (g5 a.a a.b a.c b.a b.b b.c) + 1 * f (g4 a.a a.b a.c b.a b.b b.c) := by
  simp only [directionalF,Fintype.sum_bool,t600,t601,t602,t603,t610,t611,t612,t613,t620,t621,t622,t623,t630,t631,t632,t633]
  ring

theorem sumShifts (f : Site → ℕ) : ∑ d ∈ shifts, f d =
    f 512 + (f 1537 + (f 513 + (f 1536 + (f 1024 + f 1025)))) := by
  unfold shifts
  rw [sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),
      sum_insert (by decide),sum_insert (by decide),sum_singleton]

theorem histUnpackShape (a b : GuardWord) :
    histCombine a.a a.b a.c b.a b.b b.c = directionalF atom20 0 a b +
      ∑ d ∈ shifts, directionalF atom11 d a b := by
  rw [sumShifts (fun d => directionalF atom11 d a b),subtotalF0,subtotalF1,subtotalF2,subtotalF3,
    subtotalF4,subtotalF5,subtotalF6,histCombine]
  ring

theorem histUnpackTerm (i j : Key) :
    histPairTerm i j = weight i * (weight j * (directionalF atom20 0 (word i) (word j) +
      ∑ d ∈ shifts, directionalF atom11 d (word i) (word j))) := by
  rw [←histUnpackShape,←multiplicityEq,←multiplicityEq,←mul_assoc]
  change histPairTerm i j = (multiplicity i * multiplicity j) *
    histCombine (aa i) (bb i) (cc i) (aa j) (bb j) (cc j)
  unfold histPairTerm
  dsimp only
  split
  · rename_i e;rw [e,zero_mul]
  · rfl

theorem histReadRow (i n : ℕ) : histPairRow i n = ∑ j ∈ range n, histPairTerm i j := by
  induction n with
  | zero => simp [histPairRow]
  | succ n ih => rw [histPairRow,sum_range_succ,ih,add_comm]

theorem histReadBlock (n : ℕ) : histPairBlock 0 n = ∑ i ∈ range n, histPairRow i 165 := by
  induction n with
  | zero => simp [histPairBlock]
  | succ n ih => rw [histPairBlock,sum_range_succ,ih,add_comm,Nat.zero_add]

theorem histTable (F : Key → Key → ℕ) (h : ∀ i j, F i j = histPairTerm i.val j.val) :
    (∑ i,∑ j,F i j) = histPairBlock 0 165 := by
  refine Eq.trans ?_ (histReadBlock _).symm
  refine Eq.trans ?_ (readNatural 165 (fun i => histPairRow i 165))
  refine sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ (histReadRow i.val 165).symm
  refine Eq.trans ?_ (readNatural 165 (histPairTerm i.val))
  exact sum_congr rfl fun j _ => h i j

/-- Columns regrouped by rank, for any `f` (the proof of `directions`). -/
theorem directionsF (f : ℕ → ℕ) (d : Site) :
    (∑ i : Column, ∑ j : Column, f (countBoth (realize 0 i) (realize d j))) =
      ∑ i : Rank, ∑ j : Rank, directionalF f d (word i.1) (word j.1) := by
  have perm (g : Column → ℕ) : (∑ i,g i) = ∑ r : Rank, ∑ u : Bool, ∑ v : Bool, g (u,v,r) := by
    simp_rw [Fintype.sum_prod_type]
    rewrite [sum_comm (s:=(univ : Finset Rank))]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
  simp_rw [perm]
  unfold directionalF
  refine sum_congr rfl fun i _ => ?_
  rewrite [sum_comm (s:=(univ : Finset Rank))]
  refine sum_congr rfl fun u _ => ?_
  rewrite [sum_comm (s:=(univ : Finset Rank))]
  rfl

/-- The algebra of `oriented`, for the histogram pack: abstract in the per-key terms. -/
theorem histOriented (A : Key → Key → ℕ) (B : Site → Key → Key → ℕ)
    (h : ∀ i j : Key, histPairTerm i.val j.val =
      weight i * (weight j * (A i j + ∑ d ∈ shifts, B d i j))) :
    (∑ i : Rank, ∑ j : Rank, A i.1 j.1) + ∑ d ∈ shifts, ∑ i : Rank, ∑ j : Rank, B d i.1 j.1 =
      histPairPack := by
  have r : (∑ i : Rank, ∑ j : Rank, A i.1 j.1) +
      ∑ d ∈ shifts, ∑ i : Rank, ∑ j : Rank, B d i.1 j.1 =
      ∑ i : Rank, ∑ j : Rank, (A i.1 j.1 + ∑ d ∈ shifts, B d i.1 j.1) := by
    rw [sum_comm (s:=shifts),←sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s:=shifts),←sum_add_distrib]
  let g := fun i j => A i j + ∑ d ∈ shifts, B d i j
  have t := histTable (fun i j => weight i * (weight j * g i j)) (fun i j => (h i j).symm)
  exact r.trans ((weightsTwo g).trans (t.trans histPair_eq))

def histA (i j : Key) : ℕ := directionalF atom20 0 (word i) (word j)
def histB (d : Site) (i j : Key) : ℕ := directionalF atom11 d (word i) (word j)

theorem histUnpackAB (i j : Key) : histPairTerm i.val j.val =
    weight i * (weight j * (histA i j + ∑ d ∈ shifts, histB d i j)) := by
  unfold histA histB
  exact histUnpackTerm i j

theorem colA : (∑ i : Column, ∑ j : Column, atom20 (countBoth (realize 0 i) (realize 0 j))) =
    ∑ i : Rank, ∑ j : Rank, histA i.1 j.1 := by
  unfold histA
  exact directionsF atom20 0

theorem colB (d : Site) :
    (∑ i : Column, ∑ j : Column, atom11 (countBoth (realize 0 i) (realize d j))) =
    ∑ i : Rank, ∑ j : Rank, histB d i.1 j.1 := by
  unfold histB
  exact directionsF atom11 d

/-- L1: the pair pack is the sum of atoms over the actual column pairs. -/
theorem pairPack_sum : histPairPack =
    (∑ i : Column, ∑ j : Column, atom20 (countBoth (realize 0 i) (realize 0 j))) +
      ∑ d ∈ shifts, ∑ i : Column, ∑ j : Column, atom11 (countBoth (realize 0 i) (realize d j)) := by
  have o := histOriented histA histB histUnpackAB
  have e : (∑ d ∈ shifts, ∑ i : Column, ∑ j : Column,
      atom11 (countBoth (realize 0 i) (realize d j))) =
      ∑ d ∈ shifts, ∑ i : Rank, ∑ j : Rank, histB d i.1 j.1 :=
    sum_congr rfl fun d _ => colB d
  exact ((congrArg₂ (· + ·) colA e).trans o).symm

/-! ### L2: one helper, the diagonal of the pair table -/

theorem diagonal (u v : Bool) (a : GuardWord) :
    countBoth (orient 0 u v a) (orient 0 u v a) = g0 a.a a.b a.c a.a a.b a.c := by
  cases u <;> cases v
  · exact t000 a a
  · exact t011 a a
  · exact t022 a a
  · exact t033 a a

theorem hist10ReadBlock (n : ℕ) : hist10Block n = ∑ i ∈ range n, hist10Term i := by
  induction n with
  | zero => simp [hist10Block]
  | succ n ih => rw [hist10Block,sum_range_succ,ih,add_comm]

theorem hist10UnpackTerm (i : Key) :
    hist10Term i = weight i * (4 * atom10 (g0 (word i).a (word i).b (word i).c
      (word i).a (word i).b (word i).c)) := by
  rw [←multiplicityEq]
  change hist10Term i = multiplicity i * (4 * atom10 (g0 (aa i) (bb i) (cc i) (aa i) (bb i) (cc i)))
  unfold hist10Term
  dsimp only
  split
  · rename_i e;rw [e,zero_mul]
  · ring

/-- L2: the lone pack is the sum of atoms over the actual columns. -/
theorem lonePack_sum : hist10Pack =
    ∑ i : Column, atom10 (countBoth (realize 0 i) (realize 0 i)) := by
  let F : Key → ℕ := fun i => 4 * atom10 (g0 (word i).a (word i).b (word i).c
      (word i).a (word i).b (word i).c)
  have perm (g : Column → ℕ) : (∑ i,g i) = ∑ r : Rank, ∑ u : Bool, ∑ v : Bool, g (u,v,r) := by
    simp_rw [Fintype.sum_prod_type]
    rewrite [sum_comm (s:=(univ : Finset Rank))]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
  have d : (∑ r : Rank, F r.1) =
      ∑ i : Column, atom10 (countBoth (realize 0 i) (realize 0 i)) := by
    rw [perm]
    refine sum_congr rfl fun r _ => ?_
    change F r.1 = ∑ u : Bool, ∑ v : Bool,
      atom10 (countBoth (orient 0 u v (word r.1)) (orient 0 u v (word r.1)))
    simp only [diagonal, Fintype.sum_bool, F]
    ring
  have c : (∑ i : Key, weight i * F i) = ∑ i : Key, hist10Term i.val :=
    sum_congr rfl fun i _ => (hist10UnpackTerm i).symm
  exact hist10_eq.symm.trans ((hist10ReadBlock 165).trans
    ((readNatural 165 hist10Term).symm.trans (c.symm.trans ((fromWeights F).trans d))))

/-! ### Digits -/

theorem digit_extract (B : ℕ) (D : ℕ → ℕ) (hD : ∀ k, D k < B) (K j : ℕ) :
    (∑ k ∈ range K, D k * B^k) / B^j % B = if j < K then D j else 0 := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (hD 0)
  induction K generalizing D j with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ']
    have e : (∑ k ∈ range K, D (k+1) * B^(k+1)) + D 0 * B^0 =
        D 0 + B * ∑ k ∈ range K, D (k+1) * B^k := by
      rw [pow_zero, mul_one, mul_sum, add_comm]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [pow_succ]
      ring
    rw [e]
    cases j with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hD 0)]
      simp
    | succ j =>
      rw [pow_succ', ←Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (hD 0), Nat.zero_add, ih (fun k => D (k+1)) (fun k => hD (k+1)) j]
      simp only [Nat.succ_lt_succ_iff]

theorem countLe (a b : End) : countBoth a b ≤ 1020 := by
  rewrite [countActual]
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℕ)) (fun i _ => ?_)) ?_
  · split <;> omega
  · rw [sum_const,card_univ,cardColumn];decide

/-- Turning one power into a digit sum: `B^m = Σ_{k<K} [k = m] B^k` for `m < K`. -/
theorem pow_as_digits (B m K : ℕ) (h : m < K) :
    B^m = ∑ k ∈ range K, (if k = m then 1 else 0) * B^k := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_eq' (range K) m (fun k => B^k), if_pos (mem_range.2 h)]

theorem ind_sum_le {α : Type} (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (∑ a ∈ s, if p a then (1:ℕ) else 0) ≤ s.card := by
  refine le_trans (sum_le_sum (g:=fun _ => (1:ℕ)) (fun a _ => ?_)) ?_
  · split <;> omega
  · rw [sum_const, smul_eq_mul, mul_one]

/-- The count of a centered column pair. -/
def cnt0 (p : Column × Column) : ℕ := countBoth (realize 0 p.1) (realize 0 p.2)
/-- The count of an (offset, column pair) triple. -/
def cntS (q : Site × (Column × Column)) : ℕ := countBoth (realize 0 q.2.1) (realize q.1 q.2.2)
theorem cnt0_le (p : Column × Column) : cnt0 p ≤ 1020 := countLe _ _
theorem cntS_le (q : Site × (Column × Column)) : cntS q ≤ 1020 := countLe _ _

/-- The number of columns with a given lone count. -/
def guardLoneCount (x : ℕ) : ℕ :=
  ∑ i : Column, if countBoth (realize 0 i) (realize 0 i) = x then 1 else 0

/-- The number of centered column pairs with a given count. -/
def guardCenterCount (x : ℕ) : ℕ :=
  ∑ p : Column × Column, if cnt0 p = x then 1 else 0

/-- The number of (offset in `shifts`, column pair) triples with a given count. -/
def guardSideCount (x : ℕ) : ℕ :=
  ∑ q ∈ shifts ×ˢ (univ : Finset (Column × Column)),
    if cntS q = x then 1 else 0

theorem atom10_eq (t : ℕ) : atom10 t = (2^16)^t := by
  rw [atom10, Nat.shiftLeft_eq, one_mul, ←pow_mul]
theorem atom20_eq (t : ℕ) : atom20 t = (2^24)^(2*t) := by
  rw [atom20, Nat.shiftLeft_eq, one_mul, ←pow_mul]; ring_nf
theorem atom11_eq (t : ℕ) : atom11 t = (2^24)^(2*t+1) := by
  rw [atom11, Nat.shiftLeft_eq, one_mul, ←pow_mul]; ring_nf

theorem lonePack_digits : hist10Pack = ∑ k ∈ range 1021, guardLoneCount k * (2^16)^k := by
  refine lonePack_sum.trans ?_
  simp_rw [atom10_eq]
  rw [sum_congr rfl fun i _ => pow_as_digits (2^16) _ 1021
    (Nat.lt_succ_of_le (countLe (realize 0 i) (realize 0 i))), sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [guardLoneCount, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : countBoth (realize 0 i) (realize 0 i) = k
  · simp [h]
  · simp [h, Ne.symm h]

theorem hist10Count_eq (x : ℕ) : hist10Count x = guardLoneCount x := by
  have hD (k : ℕ) : guardLoneCount k < 2^16 := by
    refine lt_of_le_of_lt (ind_sum_le _ _) ?_
    rw [card_univ, cardColumn]; decide
  have e := digit_extract (2^16) guardLoneCount hD 1021 x
  rw [←lonePack_digits] at e
  rw [hist10Count, show (65536:ℕ) = 2^16 by norm_num, Nat.shiftRight_eq_div_pow, pow_mul, e]
  split
  · rfl
  · rename_i h
    unfold guardLoneCount
    refine (sum_eq_zero fun i _ => ?_).symm
    have := countLe (realize 0 i) (realize 0 i)
    rw [if_neg (by omega)]

/-- The pair-pack digits: even positions carry the centered counts, odd the side counts. -/
def pairDigit (k : ℕ) : ℕ :=
  (∑ p : Column × Column, if k = 2 * cnt0 p then 1 else 0) +
  ∑ q ∈ shifts ×ˢ (univ : Finset (Column × Column)),
    if k = 2 * cntS q + 1 then 1 else 0

theorem sum_pow_digits {α : Type} (s : Finset α) (t : α → ℕ) (B K : ℕ)
    (ht : ∀ a ∈ s, t a < K) :
    (∑ a ∈ s, B^(t a)) = ∑ k ∈ range K, (∑ a ∈ s, if k = t a then 1 else 0) * B^k := by
  rw [sum_congr rfl fun a h => pow_as_digits B (t a) K (ht a h), sum_comm]
  exact sum_congr rfl fun k _ => (sum_mul _ _ _).symm

theorem pair_digits {α β : Type} (s : Finset α) (s' : Finset β) (t : α → ℕ) (t' : β → ℕ)
    (B K : ℕ) (ht : ∀ a ∈ s, 2 * t a < K) (ht' : ∀ b ∈ s', 2 * t' b + 1 < K)
    (D : ℕ → ℕ) (hD : ∀ k, D k = (∑ a ∈ s, if k = 2 * t a then 1 else 0) +
      ∑ b ∈ s', if k = 2 * t' b + 1 then 1 else 0) :
    (∑ a ∈ s, B^(2 * t a)) + (∑ b ∈ s', B^(2 * t' b + 1)) = ∑ k ∈ range K, D k * B^k := by
  rw [sum_pow_digits s (fun a => 2 * t a) B K ht,
    sum_pow_digits s' (fun b => 2 * t' b + 1) B K ht', ←sum_add_distrib]
  exact sum_congr rfl fun k _ => by rw [hD, add_mul]

theorem pairPack_digits : histPairPack = ∑ k ∈ range 2042, pairDigit k * (2^24)^k := by
  have e1 : (∑ i : Column, ∑ j : Column, atom20 (countBoth (realize 0 i) (realize 0 j))) =
      ∑ p ∈ (univ : Finset (Column × Column)),
        (2^24)^(2 * cnt0 p) := by
    rw [←Fintype.sum_prod_type' (f := fun i j => atom20 (countBoth (realize 0 i) (realize 0 j)))]
    exact sum_congr rfl fun p _ => atom20_eq (cnt0 p)
  have e2 : (∑ d ∈ shifts, ∑ i : Column, ∑ j : Column,
      atom11 (countBoth (realize 0 i) (realize d j))) =
      ∑ q ∈ shifts ×ˢ (univ : Finset (Column × Column)),
        (2^24)^(2 * cntS q + 1) := by
    rw [sum_product]
    refine sum_congr rfl fun d _ => ?_
    rw [←Fintype.sum_prod_type' (f := fun i j => atom11 (countBoth (realize 0 i) (realize d j)))]
    exact sum_congr rfl fun p _ => atom11_eq (cntS (d, p))
  have f := pair_digits (univ : Finset (Column × Column)) (shifts ×ˢ (univ : Finset (Column × Column)))
    cnt0
    cntS (2^24) 2042
    (fun p _ => by have := cnt0_le p; omega)
    (fun q _ => by have := cntS_le q; omega)
    pairDigit (fun k => rfl)
  exact pairPack_sum.trans ((congrArg₂ (· + ·) e1 e2).trans f)

theorem pairDigit_lt (k : ℕ) : pairDigit k < 2^24 := by
  unfold pairDigit
  have a := ind_sum_le (univ : Finset (Column × Column))
    (fun p => k = 2 * cnt0 p)
  have b := ind_sum_le (shifts ×ˢ (univ : Finset (Column × Column)))
    (fun q => k = 2 * cntS q + 1)
  rw [card_univ, Fintype.card_prod, cardColumn] at a
  rw [card_product, card_univ, Fintype.card_prod, cardColumn,
    (by decide : shifts.card = 6)] at b
  omega

theorem pairDigit_even (x : ℕ) : pairDigit (2 * x) = guardCenterCount x := by
  unfold pairDigit guardCenterCount
  rw [sum_eq_zero (s := shifts ×ˢ _) fun q _ => if_neg (by omega), add_zero]
  refine sum_congr rfl fun p _ => ?_
  by_cases h : cnt0 p = x
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

theorem pairDigit_odd (x : ℕ) : pairDigit (2 * x + 1) = guardSideCount x := by
  unfold pairDigit guardSideCount
  rw [sum_eq_zero (s := (univ : Finset (Column × Column))) fun p _ => if_neg (by omega), zero_add]
  refine sum_congr rfl fun q _ => ?_
  by_cases h : cntS q = x
  · rw [if_pos (by omega), if_pos h]
  · rw [if_neg (by omega), if_neg h]

theorem centerCount_high (x : ℕ) (h : 1020 < x) : guardCenterCount x = 0 := by
  unfold guardCenterCount
  refine sum_eq_zero fun p _ => ?_
  have := cnt0_le p
  rw [if_neg (by omega)]

theorem sideCount_high (x : ℕ) (h : 1020 < x) : guardSideCount x = 0 := by
  unfold guardSideCount
  refine sum_eq_zero fun q _ => ?_
  have := cntS_le q
  rw [if_neg (by omega)]

theorem hist20Count_eq (x : ℕ) : hist20Count x = guardCenterCount x := by
  have e := digit_extract (2^24) pairDigit pairDigit_lt 2042 (2 * x)
  rw [←pairPack_digits, pairDigit_even] at e
  rw [hist20Count, show (16777216:ℕ) = 2^24 by norm_num, Nat.shiftRight_eq_div_pow, (by ring : 48 * x = 24 * (2 * x)), pow_mul, e]
  split
  · rfl
  · exact (centerCount_high x (by omega)).symm

theorem hist11Count_eq (x : ℕ) : hist11Count x = guardSideCount x := by
  have e := digit_extract (2^24) pairDigit pairDigit_lt 2042 (2 * x + 1)
  rw [←pairPack_digits, pairDigit_odd] at e
  rw [hist11Count, show (16777216:ℕ) = 2^24 by norm_num, Nat.shiftRight_eq_div_pow, (by ring : 48 * x + 24 = 24 * (2 * x + 1)),
    pow_mul, e]
  split
  · rfl
  · exact (sideCount_high x (by omega)).symm

/-! ### Empty bins past the maxima -/

theorem hist10Pack_lt : hist10Pack < 2^(16*5) := by decide +kernel
theorem histPairPack_lt : histPairPack < 2^(48*314) := by decide +kernel

theorem hist10Count_high (x : ℕ) (h : 5 ≤ x) : hist10Count x = 0 := by
  have z : hist10Pack >>> (16 * x) = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt
      (lt_of_lt_of_le hist10Pack_lt (Nat.pow_le_pow_right (by norm_num) (by omega)))
  rw [hist10Count, z]

theorem histPair_high (x : ℕ) (h : 314 ≤ x) : hist20Count x = 0 ∧ hist11Count x = 0 := by
  have z (m : ℕ) (hm : 48*314 ≤ m) : histPairPack >>> m = 0 := by
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_eq_of_lt
      (lt_of_lt_of_le histPairPack_lt (Nat.pow_le_pow_right (by norm_num) hm))
  rw [hist20Count, hist11Count, z _ (by omega), z _ (by omega)]
  exact ⟨Nat.zero_mod _, Nat.zero_mod _⟩

/-! ### L3: the cell laws -/

theorem passBoth (a b : End) :
    Masks.pass PhysicalRanks.uniform (realize 0) (both a b) = (countBoth a b : ℚ)/1020 := by
  rewrite [Masks.pass,countActual]
  push_cast
  rewrite [sum_div]
  apply sum_congr rfl
  intro i _
  unfold PhysicalRanks.uniform Masks.ind
  split <;> ring

theorem passLone (a : End) :
    Masks.pass PhysicalRanks.uniform (realize 0) (fun _ : Unit => a) = (countBoth a a : ℚ)/1020 := by
  rw [←passBoth]
  unfold Masks.pass
  refine sum_congr rfl fun i _ => ?_
  congr 2
  unfold Guard both
  simp

/-- `deltaFormula` with any `φ` in place of `delta`. -/
theorem pairLaw (w : Bool → Site → ℚ) (φ : ℚ → ℚ) :
    Masks.average (draws w) decode (fun g => φ (Masks.pass PhysicalRanks.uniform (realize 0) g)) =
    ∑ d : Site, ∑ e : Site, w false d * w true e / 1020^2 *
      ∑ i : Column, ∑ j : Column, φ ((countBoth (realize d i) (realize e j) : ℚ)/1020) := by
  have eq : Masks.average (draws w) decode (fun g => φ (Masks.pass PhysicalRanks.uniform (realize 0) g)) =
      Masks.average (draws w) (fun _ i => realize i.1 i.2)
        (fun g => φ (Masks.pass PhysicalRanks.uniform (realize 0) g)) := rfl
  rewrite [eq,pairAverage]
  simp_rw [Fintype.sum_prod_type (α₁:=Site) (α₂:=Column)]
  refine sum_congr rfl fun d _ => ?_
  rewrite [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp_rw [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold draws perColumn
  rw [cardColumn, passBoth]
  push_cast
  ring

/-- The one-helper law. -/
theorem loneLaw (φ : ℚ → ℚ) :
    Masks.average (draws (fun _ : Unit => fill 0 1 0)) decode
      (fun g => φ (Masks.pass PhysicalRanks.uniform (realize 0) g)) =
    (∑ i : Column, φ ((countBoth (realize 0 i) (realize 0 i) : ℚ)/1020)) / 1020 := by
  rw [loneAverage]
  unfold Masks.average
  let e : (Unit → Column) ≃ Column :=
    ⟨fun f => f (),fun i _ => i,by intro f;funext j;cases j;rfl,by intro i;rfl⟩
  rw [←Equiv.sum_comp e.symm, sum_div]
  refine sum_congr rfl fun i _ => ?_
  have u : (fun h : Unit => realize 0 (e.symm i h)) = (fun _ : Unit => realize 0 i) := rfl
  simp only [u, Fintype.prod_unique, passLone]
  unfold PhysicalRanks.uniform
  change 1/1020 * _ = _
  ring

/-- A sum of `φ` over a finite set, by the value of a bounded count. -/
theorem fiber {α : Type} (s : Finset α) (t : α → ℕ) (R : ℕ) (ht : ∀ a ∈ s, t a < R)
    (φ : ℕ → ℚ) :
    (∑ a ∈ s, φ (t a)) =
      ∑ x ∈ range R, ((∑ a ∈ s, if t a = x then 1 else 0 : ℕ) : ℚ) * φ x := by
  have one (a : α) (h : a ∈ s) :
      φ (t a) = ∑ x ∈ range R, ((if t a = x then 1 else 0 : ℕ) : ℚ) * φ x := by
    rw [sum_eq_single (t a)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro hn
      exact absurd (mem_range.2 (ht a h)) hn
  rw [sum_congr rfl one, sum_comm]
  refine sum_congr rfl fun x _ => ?_
  push_cast
  rw [sum_mul]

/-- `fiber`, read through a count `c` that is empty from `N` on. -/
theorem fiber_trunc {α : Type} (s : Finset α) (t : α → ℕ) (N R : ℕ) (hNR : N ≤ R)
    (ht : ∀ a ∈ s, t a < R) (c : ℕ → ℕ) (hc : ∀ x, c x = ∑ a ∈ s, if t a = x then 1 else 0)
    (hz : ∀ x, N ≤ x → c x = 0) (φ : ℕ → ℚ) :
    (∑ a ∈ s, φ (t a)) = ∑ x ∈ range N, (c x : ℚ) * φ x := by
  rw [fiber s t R ht φ, ←sum_range_add_sum_Ico _ hNR, sum_eq_zero (s := Ico N R), add_zero]
  · exact sum_congr rfl fun x _ => by rw [hc]
  · intro x hx
    rw [←hc, hz x (mem_Ico.1 hx).1]
    simp

theorem cardPairs : (univ : Finset (Column × Column)).card = 1040400 := by
  rw [card_univ, Fintype.card_prod, cardColumn]

/-- L3, cell `(1, 0)`. -/
theorem cell10_law (φ : ℚ → ℚ) :
    Masks.average (draws (fun _ : Unit => fill 0 1 0)) decode
      (fun g => φ (Masks.pass PhysicalRanks.uniform (realize 0) g)) =
    (∑ x ∈ range 5, (hist10Count x : ℚ) * φ ((x : ℚ)/1020)) / 1020 := by
  rw [loneLaw]
  congr 1
  rw [fiber univ (fun i => countBoth (realize 0 i) (realize 0 i)) 1021
    (fun i _ => Nat.lt_succ_of_le (countLe _ _)) (fun x => φ ((x : ℚ)/1020))]
  rw [←sum_range_add_sum_Ico _ (by norm_num : 5 ≤ 1021), sum_eq_zero (s := Ico 5 1021), add_zero]
  · refine sum_congr rfl fun x _ => ?_
    rw [hist10Count_eq]; rfl
  · intro x hx
    rw [←guardLoneCount, ←hist10Count_eq, hist10Count_high x (mem_Ico.1 hx).1]
    simp

/-- L3, cell `(2, 0)`. -/
theorem cell20_law (φ : ℚ → ℚ) :
    Masks.average (draws (posPair false)) decode
      (fun g => φ (Masks.pass PhysicalRanks.uniform (realize 0) g)) =
    (∑ x ∈ range 314, (hist20Count x : ℚ) * φ ((x : ℚ)/1020)) / 1040400 := by
  rw [pairLaw]
  have h' (s : Site) : posPair false true s = if s = 0 then 1 else 0 := fixedFill s
  have h'' (s : Site) : posPair false false s = if s = 0 then 1 else 0 := fixedFill s
  rw [sum_eq_single 0, sum_eq_single 0]
  · rw [h'', h', if_pos rfl, ←Fintype.sum_prod_type'
      (f := fun i j => φ ((countBoth (realize 0 i) (realize 0 j) : ℚ)/1020))]
    rw [show (1:ℚ) * 1 / 1020^2 = 1/1040400 by norm_num, one_div_mul_eq_div]
    refine congrArg (· / (1040400:ℚ)) ?_
    exact fiber_trunc univ cnt0
      314 1021 (by norm_num) (fun p _ => Nat.lt_succ_of_le (cnt0_le p)) hist20Count
      (fun x => by rw [hist20Count_eq, guardCenterCount])
      (fun x hx => (histPair_high x hx).1) (fun x => φ ((x : ℚ)/1020))
  · intro e _ ne
    rw [h', if_neg ne]; simp
  · simp
  · intro d _ ne
    rw [h'', if_neg ne]; simp
  · simp

set_option maxRecDepth 20000 in
/-- L3, cell `(1, 1)`. -/
theorem cell11_law (φ : ℚ → ℚ) :
    Masks.average (draws (posPair true)) decode
      (fun g => φ (Masks.pass PhysicalRanks.uniform (realize 0) g)) =
    (∑ x ∈ range 314, (hist11Count x : ℚ) * φ ((x : ℚ)/1020)) / 6242400 := by
  rw [pairLaw]
  have hf (s : Site) : posPair true false s = if s = 0 then 1 else 0 := fixedFill s
  have ht (s : Site) : posPair true true s = if s ∈ shifts then 1/6 else 0 := otherFill s
  rw [sum_eq_single 0]
  · rw [hf, if_pos rfl]
    have t (e : Site) : 1 * posPair true true e / 1020^2 *
        (∑ i : Column, ∑ j : Column, φ ((countBoth (realize 0 i) (realize e j) : ℚ)/1020)) =
        if e ∈ shifts then (∑ p : Column × Column,
          φ ((countBoth (realize 0 p.1) (realize e p.2) : ℚ)/1020)) / 6242400 else 0 := by
      rw [ht, ←Fintype.sum_prod_type'
        (f := fun i j => φ ((countBoth (realize 0 i) (realize e j) : ℚ)/1020))]
      split <;> ring
    simp_rw [t]
    rw [←sum_filter, filter_mem_eq_inter, univ_inter, ←sum_div]
    have sp : (∑ e ∈ shifts, ∑ p : Column × Column,
        φ ((countBoth (realize 0 p.1) (realize e p.2) : ℚ)/1020)) =
        ∑ q ∈ shifts ×ˢ (univ : Finset (Column × Column)),
          φ ((countBoth (realize 0 q.2.1) (realize q.1 q.2.2) : ℚ)/1020) := by
      rw [sum_product]
    rw [sp]
    congr 1
    exact fiber_trunc (shifts ×ˢ (univ : Finset (Column × Column)))
      cntS
      314 1021 (by norm_num) (fun q _ => Nat.lt_succ_of_le (cntS_le q)) hist11Count
      (fun x => by rw [hist11Count_eq, guardSideCount])
      (fun x hx => (histPair_high x hx).2) (fun x => φ ((x : ℚ)/1020))
  · intro d _ ne
    rw [hf, if_neg ne]; simp
  · simp

/-- The moments of the three cells from the histograms. -/
theorem cell10_moment (d : ℕ) :
    moment 0 (fun _ : Unit => fill 0 1 0) d =
      (∑ x ∈ range 5, (hist10Count x : ℚ) * ((x : ℚ)/1020)^d) / 1020 :=
  cell10_law (fun y => y^d)

theorem cell20_moment (d : ℕ) :
    moment 0 (posPair false) d =
      (∑ x ∈ range 314, (hist20Count x : ℚ) * ((x : ℚ)/1020)^d) / 1040400 :=
  cell20_law (fun y => y^d)

theorem cell11_moment (d : ℕ) :
    moment 0 (posPair true) d =
      (∑ x ∈ range 314, (hist11Count x : ℚ) * ((x : ℚ)/1020)^d) / 6242400 :=
  cell11_law (fun y => y^d)

#print axioms subtotalF0
#print axioms histUnpackTerm
#print axioms directionsF
#print axioms histOriented
#print axioms pairPack_sum
#print axioms pairPack_digits
#print axioms fiber_trunc
#print axioms diagonal
#print axioms lonePack_sum
#print axioms digit_extract
#print axioms hist10Count_eq
#print axioms hist20Count_eq
#print axioms hist11Count_eq
#print axioms hist10Count_high
#print axioms histPair_high
#print axioms passBoth
#print axioms passLone
#print axioms pairLaw
#print axioms loneLaw
#print axioms fiber
#print axioms cell10_law
#print axioms cell20_law
#print axioms cell11_law
#print axioms cell10_moment
#print axioms cell20_moment
#print axioms cell11_moment
end
end Short2755.Primary.RootGame.Alias29.FastPairs
