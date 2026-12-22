import Uniform2754ChainFootprintPortFields

/-! In the fourth terminal the flag sum counts tag one twice. Recover its
    extra copy by the same signed evaluation as the main late rows. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Fourth
open _root_.Alias29 Finset Sparse
noncomputable section
set_option maxHeartbeats 2300000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

def empty := first false false false false
def finish := first false false false true

def extra (A : Deck) (N k d : ℕ) (i : Bool) (s : ℕ) :=
  mixN d (fun e => atCell A N k e (d-e) i true 1 s)

def single (u b d R T L : ℕ) (i : Bool) :=
  if i then 0 else
    2*(sparseGather u b d false R T L empty finish -
       sparseGather u b d true R T L empty finish)

theorem second (u b e l R T L : ℕ) (i : Bool) :
    matrix u b e l R T L i true 1 =
      if i then 0 else
        let g := fun v => PairLite.gathered u b (fun x : Bool => if x then l else e) v R T L empty finish
        2*(g false - g true) := by
  cases i <;> simp only [matrix,quoted,Bool.or_true,Bool.false_or, Bool.true_or,
    Bool.false_eq_true,if_false,if_true,show (1:ℕ) ≠ 2 by decide,one_ne_zero,Nat.zero_add]
  rfl

theorem mix_sub (d : ℕ) (f g : ℕ → ℕ) (h : ∀ j, g j ≤ f j) :
    mixN d (fun e => 2*(f e - g e)) = 2*(mixN d f - mixN d g) := by
  simp only [two_mul,mix_add]
  have cut : mixN d (fun e => f e - g e) = mixN d f - mixN d g := by
    simp only [mixN,Nat.mul_sub]
    apply sum_tsub_distrib
    intro j _
    exact Nat.mul_le_mul_left _ (h j)
  rw [cut]

theorem single_eq (u b d R T L : ℕ) (i : Bool)
    (lifted : Lifted u b R T L) (thin : Thin u b R T L) :
    single u b d R T L i = mixN d (fun e => matrix u b e (d-e) R T L i true 1) := by
  simp only [second,single]
  cases i
  · let g := fun v e => PairLite.gathered u b (split d e) v R T L empty finish
    change 2*(sparseGather u b d false R T L empty finish -
        sparseGather u b d true R T L empty finish) =
      mixN d (fun e => 2*(g false e - g true e))
    rw [mix_sub d (g false) (g true) (fun j => thin (split d j) empty finish)]
    have spec (v : Bool) : mixN d (g v) = sparseGather u b d v R T L empty finish := by
      simpa only [g,sparseGather,mixGather,sparseSum,gatherSum,wrap_ok] using
        mixGather_eq u b d v R T L empty finish lifted
    rw [spec,spec]
  · simp [mixN]

theorem grid_eq (A : Deck) (N u b d R T : ℕ) (i : Bool)
    (rows : Rows A N u b) (hd : d ≤ N)
    (lifted : Lifted u b R T (N-d)) (thin : Thin u b R T (N-d)) :
    single u b d R T (N-d) i = gridValue N d R T (fun k => extra A N k d i) := by
  rw [single_eq _ _ _ _ _ _ _ lifted thin]
  let F := fun e k s => atCell A N k e (d-e) i true 1 s
  trans mixN d (fun e => gridValue N d R T (F e))
  · apply sum_congr rfl
    intro e he
    exact congrArg (d.choose e * ·)
      (rows d e hd (Nat.le_of_lt_succ (mem_range.mp he)) R T i true 1)
  · rw [grid_mix]
    rfl

theorem single_le (u b d L : ℕ) (i : Bool)
    (covered : Covered u b L) (lifted : Lifted u b 1 1 L) (thin : Thin u b 1 1 L) :
    single u b d 1 1 L i ≤ budget u b d L i := by
  apply le_trans _ (bounded u b d L i true covered lifted)
  rw [single_eq _ _ _ _ _ _ _ lifted thin,← pooled_eq _ _ _ _ _ _ _ _ lifted thin]
  apply mix_mono
  intro e
  rw [matrixAll]
  exact le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)

def word (N u b d w : ℕ) (i : Bool) :=
  let R := 2^w
  single u b d R (R^(N+1)) (N-d) i

theorem word_eq (A : Deck) (N u b d w k s : ℕ) (i : Bool)
    (rows : Rows A N u b)
    (lifted : ∀ R T, Lifted u b R T (N-d)) (thin : ∀ R T, Thin u b R T (N-d))
    (covered : Covered u b (N-d))
    (lim : budget u b d (N-d) i < 2^w) (hk : k+d ≤ N) (hs : s ≤ k+d) :
    Port.fields N w (word N u b d w i) k s = extra A N k d i s := by
  have conv (R T) := grid_eq A N u b d R T i rows (by omega) (lifted R T) (thin R T)
  have bound := lt_of_le_of_lt (single_le u b d (N-d) i covered (lifted 1 1) (thin 1 1)) lim
  rw [conv] at bound
  rw [Port.fields,← flat_read _ _ _ _ _ (by omega),word,conv]
  exact grid_read N d (fun k => extra A N k d i) k s _ hk hs bound

abbrev Rates := ℕ → ℕ → Bool → ℕ → ℕ

def last (A : Deck) (N k d : ℕ) (i : Bool) (s : ℕ) :=
  mixN d (fun e =>
    let G := atCell A N k e (d-e) i true
    (G 0 s + 2*G 1 s) + G 2 s)

theorem last_eq (A : Deck) (N k d : ℕ) (i : Bool) (s : ℕ) :
    last A N k d i s = Blend.combine A N k d i true s + extra A N k d i s := by
  have join (f g : ℕ → ℕ) : (∑ e ∈ range (d+1), d.choose e * f e) + mixN d g =
      mixN d (fun e => f e + g e) := (mix_add d f g).symm
  simp only [Blend.combine,rowSum_eq,extra,join,last]
  apply sum_congr rfl
  intro e _
  simp only [Blend.three,two_mul]
  congr 1
  ac_rfl

def Direct (A : Deck) (N : ℕ) (g : Rates) :=
  ∀ k d i s, k+d ≤ N → s ≤ k+d → g k d i s = last A N k d i s

def Words (A : Deck) (N u b : ℕ) :=
  ∀ d w i, budget u b d (N-d) i < 2^w → ∀ k s, k+d ≤ N → s ≤ k+d →
    Port.fields N w (word N u b d w i) k s = extra A N k d i s

def adjusted (A : Deck) (B : Port.Cache) (N w : ℕ) (Z : ℕ → ℕ) : Rates :=
  fun k d i s => Port.value A B N k d i true s +
    if i then 0 else Port.fields N w (Z d) k s

theorem adjusted_ok {A : Deck} {B : Port.Cache} {N u b w : ℕ} {Z : ℕ → ℕ}
    (main : Port.Valid A N B) (h : Words A N u b)
    (lim : ∀ d, d ≤ N → ∀ i, budget u b d (N-d) i < 2^w)
    (z : ∀ d, d ≤ N → word N u b d w false = Z d) :
    Direct A N (adjusted A B N w Z) := by
  intro k d i s hk hs
  have hd : d ≤ N := by omega
  rw [adjusted,Port.value_eq main _ _ _ _ _ hs,last_eq,← h d w i (lim d hd i) k s hk hs]
  cases i
  · rw [z d hd]
    rfl
  · simp only [if_true,word,single,Port.fields,Index.digit,Nat.shiftRight_eq_div_pow,
      Nat.zero_div,Nat.zero_mod]

theorem words {A : Deck} {N u b : ℕ} (h : Agrees A N u b) : Words A N u b := by
  intro d w i bound k s hk hs
  exact word_eq A N u b d w k s i (Gather.rows h) (fun R T => Gather.lifted u b R T _)
    (fun R T => Gather.thin u b R T _) (Gather.covered u b _) bound hk hs

#print axioms words
#print axioms adjusted_ok
#print axioms word_eq
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Gather.Fourth
