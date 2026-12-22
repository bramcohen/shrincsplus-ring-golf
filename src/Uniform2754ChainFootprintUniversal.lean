import Uniform2754ChainFootprintFourthTag
import Uniform2754ChainFootprintPortProposal
import Uniform2754ChainPrefixProofSparseFourth

/-! Certify each degree once at the largest load. The channel at a legal
    coordinate is independent of the unused part of the deck. -/

namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Universal
open _root_.Alias29 Sparse
set_option maxHeartbeats 2200000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

def sum (u b d : ℕ) (v : Bool) (R T L : ℕ) :=
  let t := FastRows.cap b + 1
  if term u b d v R Fourth.empty t t t t = 0 then 0 else
  (wrap (fun x y z w =>
    let j := PairLite.calcOrient b Fourth.finish x y z w
    if j=0 then 0 else
      j * (term u b d v R Fourth.empty x y z w *
        geom (T*PairLite.center b R x y z w) L : ℕ)) (points b)).toNat

def piece (N u b d w : ℕ) :=
  let R := 2^w
  let T := R^(N+1)
  2*(sum u b d false R T (N-d) - sum u b d true R T (N-d))

theorem piece_ok (N u b d w : ℕ) : piece N u b d w = Fourth.word N u b d w false := by
  simp only [piece,sum,geom_eq,Fourth.word,Fourth.single,sparseGather,sparseSum,
    Bool.false_eq_true,if_false]

abbrev Line := Proposal.Words × ℕ

/-! Generate the fifth candidate here so a larger table can be built
    without importing the numerical load-six instance. -/
def correction (N d : ℕ) (points : List Proposal.Point) : ℕ :=
  2 * (points.foldl (fun (sum : ℤ) p =>
    let c := p.z₀ false true * p.a false * p.b false * p.c false
    if c=0 then sum else
    sum + p.m*c*((p.plain^d : ℕ) - (p.thin^d : ℕ) : ℤ)*geom p.center (N-d)) 0).toNat

def build (N u b d w : ℕ) : Line :=
  let p := Proposal.prepare N u b w
  (Proposal.group N d p, correction N d p)

abbrev Check (N u b d w : ℕ) (x : Line) :=
  Proposal.Correct N u b w d [x.1] 0 ∧ piece N u b d w = x.2

#print axioms piece_ok

open Finset
noncomputable section
set_option maxHeartbeats 2000000

abbrev Book := ℕ → Line

def Complete (N u b : ℕ) (w : ℕ → ℕ) (V : Book) :=
  ∀ d, d ≤ N → Check N u b d (w d) (V d)

def cache (N : ℕ) (w : ℕ → ℕ) (V : Book) : Port.Cache :=
  fun d i o => if d ≤ N then
    some (Port.fields N (w d) (Proposal.entry [(V d).1] 0 i o)) else none

def finalRates (A : Deck) (N : ℕ) (w : ℕ → ℕ) (V : Book) :=
  fun k d (i : Bool) s => Port.value A (cache N w V) N k d i true s +
    if i then 0 else Port.fields N (w d) (V d).2 k s

variable {A B : Deck} {n N u b : ℕ} {w : ℕ → ℕ} {V : Book}

theorem valid (hv : Complete N u b w V) (h : Images A N u b) :
    Port.Valid A N (cache N w V) := by
  intro d i o g he
  rw [cache] at he
  split at he
  · rename_i hd
    cases he
    have q := (hv d hd).1 i o
    exact h.hit q.1 q.2
  · cases he

theorem direct (hv : Complete N u b w V) (h : Images A N u b)
    (z : Fourth.Words A N u b) : Fourth.Direct A N (finalRates A N w V) := by
  intro k d i s hk hs
  have hd : d ≤ N := by omega
  have lim := ((hv d hd).1 i true).1
  have match_word := z d (w d) i lim k s hk hs
  rw [finalRates,Port.value_eq (valid hv h) _ _ _ _ _ hs,Fourth.last_eq,←match_word]
  cases i
  · rw [←piece_ok,(hv d hd).2]
    rfl
  · simp only [if_true,Fourth.word,Fourth.single,Port.fields,Index.digit,
      Nat.shiftRight_eq_div_pow,Nat.zero_div,Nat.zero_mod]

def Same (A : Deck) (N : ℕ) (B : Deck) (n : ℕ) :=
  ∀ k e l s, k+e+l ≤ n → s ≤ k+e+l → ∀ i o (j : Fin 3),
    atCell A N k e l i o j.val s = atCell B n k e l i o j.val s

theorem combine_eq (same : Same A N B n) (k d : ℕ) (i o : Bool) (s : ℕ)
    (hk : k+d ≤ n) (hs : s ≤ k+d) :
    Blend.combine A N k d i o s = Blend.combine B n k d i o s := by
  simp only [Blend.combine,rowSum_eq]
  apply sum_congr rfl
  intro e he
  have le := Nat.le_of_lt_succ (mem_range.mp he)
  have eq := same k e (d-e) s (by omega) (by omega) i o
  exact congrArg (d.choose e * ·)
    (congrArg₂ Nat.add (congrArg₂ Nat.add (eq 0) (eq 1)) (eq 2))

theorem restrict {C : Port.Cache} (v : Port.Valid A N C) (le : n ≤ N)
    (same : Same A N B n) : Port.Valid B n C := by
  intro d i o g hit k s hk hs
  rw [←combine_eq same k d i o s hk hs]
  exact v d i o g hit k s (le_trans hk le) hs

theorem restrict_final {F : Fourth.Rates} (v : Fourth.Direct A N F) (le : n ≤ N)
    (same : Same A N B n) : Fourth.Direct B n F := by
  intro k d i s hk hs
  rw [v k d i s (le_trans hk le) hs,Fourth.last_eq,Fourth.last_eq,combine_eq same k d i true s hk hs]
  apply congrArg (Blend.combine B n k d i true s + ·)
  unfold Fourth.extra mixN
  refine sum_congr rfl fun e he => ?_
  have le' := Nat.le_of_lt_succ (mem_range.mp he)
  exact congrArg (d.choose e * ·) (same k e (d-e) s (by omega) (by omega) i true 1)

#print axioms valid
#print axioms direct
#print axioms restrict
#print axioms restrict_final

theorem same {A B : Deck} {N n u b : ℕ} (h₁ : Agrees A N u b) (h₂ : Agrees B n u b)
    (le : n ≤ N) : Same A N B n := by
  intro k e l s hk hs i o j
  exact (Sparse.atAgreed h₁ i o j (le_trans hk le) hs).trans
    (Sparse.atAgreed h₂ i o j hk hs).symm

#print axioms same

theorem smaller {B : Deck} {n N u b : ℕ} {w : ℕ → ℕ} {V : Book}
    (hv : Complete N u b w V) (a : Images (Port.physical N u b) N u b)
    (matchCells : Same (Port.physical N u b) N B n)
    (le : n ≤ N) : Port.Valid B n (cache N w V) :=
  restrict (valid hv a) le matchCells

theorem final_smaller {B : Deck} {n N u b : ℕ} {w : ℕ → ℕ} {V : Book}
    (hv : Complete N u b w V) (a : Images (Port.physical N u b) N u b)
    (z : Fourth.Words (Port.physical N u b) N u b)
    (matchCells : Same (Port.physical N u b) N B n)
    (le : n ≤ N) : Fourth.Direct B n (finalRates (Port.physical N u b) N w V) :=
  restrict_final (direct hv a z) le matchCells

#print axioms smaller
#print axioms final_smaller

theorem transfer {D : Deck} {m : ℕ} (hv : Complete N u b w V)
    (ha : Agrees D m u b) (le : m ≤ N) : Port.Valid D m (cache N w V) := by
  have ag := Port.physical_agrees N u b
  exact smaller hv (Gather.images ag) (same ag ha le) le

theorem transfer_final {D : Deck} {m : ℕ} (hv : Complete N u b w V)
    (ha : Agrees D m u b) (le : m ≤ N) :
    Fourth.Direct D m (finalRates (Port.physical N u b) N w V) := by
  have ag := Port.physical_agrees N u b
  exact final_smaller hv (Gather.images ag) (Fourth.words ag) (same ag ha le) le

#print axioms transfer
#print axioms transfer_final
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Universal
