import Uniform2754ChainFootprintRollFastTrial6
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring

/-! In a pool, one variable records the total number of arrivals.
The coefficient for a split is the univariate coefficient times the
binomial multiplicity. Aggregate the deck over those splits and over
the three tags before reading any continuation prices. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Blend
open Finset _root_.Alias29.Radix
open Sparse.Roll
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 64000
set_option exponentiation.threshold 20000000
set_option Elab.async false

theorem expansion (n : ℕ) (L : List Packed.Pair) (hl : L.length ≤ n) :
    ∃ c : ℕ → ℕ, (∀ d, L.length < d → c d = 0) ∧
      ∀ x, Packed.value L x 0 = ∑ d ∈ range (n+1), c d * x^d := by
  induction L with
  | nil =>
    refine ⟨fun j => if j=0 then 1 else 0, ?_, ?_⟩
    · intro d h
      exact if_neg (by simp at h; omega)
    · intro x
      simp [Packed.value, ite_mul]
  | cons a L ih =>
    simp only [List.length_cons] at hl
    obtain ⟨c,zero,h⟩ := ih (by omega)
    refine ⟨fun d => c d + if d=0 then 0 else a false*c (d-1), ?_, ?_⟩
    · intro d hd
      simp only [List.length_cons] at hd
      simp [zero d (by omega), zero (d-1) (by omega)]
    · intro x
      have tail : Packed.value (a::L) x 0 = (1+a false*x)*Packed.value L x 0 := by
        simp [Packed.value]
      rw [tail, h]
      simp only [add_mul, sum_add_distrib]
      rw [sum_range_succ' (f := fun d => (if d=0 then 0 else a false*c (d-1)) * x^d)]
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true,
        zero_mul, Nat.add_zero, one_mul]
      rw [sum_range_succ (f := fun d => c d * x^d),zero n (by omega),zero_mul,
        Nat.add_zero,mul_sum]
      congr 1
      exact sum_congr rfl fun d _ => by rw [pow_succ]; ring

theorem join_vars (L : List Packed.Pair) (hs : ∀ j ∈ L, j true = j false) (x y : ℕ) :
    Packed.value L x y = Packed.value L (x+y) 0 := by
  unfold Packed.value
  congr 1
  exact List.map_congr_left fun a ha => by rw [hs a ha,mul_add]; omega

def splitValue (n : ℕ) (c : ℕ → ℕ) (j : ℕ) :=
  let e := j%(n+1)
  let d := e + j/(n+1)
  if d ≤ n then c d * d.choose e else 0

theorem split_slot (n d e : ℕ) (c : ℕ → ℕ) (hd : d ≤ n) (he : e ≤ d) :
    splitValue n c (slot n d e) = c d * d.choose e := by
  obtain ⟨h₁, h₂, _⟩ := slotEq n d e hd he
  simp only [splitValue,h₁,h₂,Nat.add_sub_of_le he,if_pos hd]

theorem split_encode (n R : ℕ) (c : ℕ → ℕ) :
    _root_.Alias29.Radix.encode R ((n+1)^2) (splitValue n c) =
      ∑ d ∈ range (n+1), c d * (R + R^(n+1))^d := by
  unfold _root_.Alias29.Radix.encode
  have all : ∀ j, splitValue n c j * R^j =
      if j%(n+1)+j/(n+1) ≤ n then splitValue n c j * R^j else 0 := by
    intro j
    split
    · rfl
    · rename_i h
      simp only [splitValue, if_neg h, zero_mul]
  rw [sum_congr rfl (fun j _ => all j),triangle n (fun j => splitValue n c j * R^j)]
  apply sum_congr rfl
  intro d hd
  rw [add_pow, mul_sum]
  apply sum_congr rfl
  intro e he
  rw [split_slot n d e c (Nat.le_of_lt_succ (mem_range.mp hd)) (Nat.le_of_lt_succ (mem_range.mp he)),
    slot,pow_add,pow_mul,Nat.cast_id]
  ring

theorem digit_bound {n R : ℕ} {c : ℕ → ℕ}
    (h : (∑ d ∈ range (n+1), c d*2^d) < R) (d : ℕ) (hd : d ≤ n) :
    c d * 2^d < R := by
  apply lt_of_le_of_lt _ h
  exact single_le_sum (f := fun d => c d * 2^d) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (Nat.lt_succ_of_le hd))

theorem choose_le (d e : ℕ) : d.choose e ≤ 2^d := by
  by_cases he : e ≤ d
  · rw [← Nat.sum_range_choose]
    exact single_le_sum (f := d.choose) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (Nat.lt_succ_of_le he))
  · rw [Nat.choose_eq_zero_of_lt (by omega : d < e)]
    exact Nat.zero_le _

def coeff (L : List Packed.Pair) (d : ℕ) :=
  let R := Packed.base L
  (Packed.value L R 0 / R^d) % R

theorem coeff_spec (n : ℕ) (L : List Packed.Pair)
    (hl : L.length ≤ n) (hs : ∀ j ∈ L, j true = j false) :
    (∀ d e, d ≤ n → e ≤ d →
      (Packed.packed L n / Packed.base L ^ slot n d e) % Packed.base L =
        coeff L d * d.choose e) ∧
    (∀ d, d ≤ n → L.length < d → coeff L d = 0) := by
  obtain ⟨c,zero,h⟩ := expansion n L hl
  let R := Packed.base L
  have pos : 0 < R := Nat.succ_pos _
  have small : (∑ d ∈ range (n+1), c d * 2^d) < R := by
    change _ < Packed.value L 1 1 + 1
    rw [join_vars L hs,h]
    exact Nat.lt_succ_self _
  have narrow : ∀ d, d ≤ n → coeff L d = c d := by
    intro d hd
    have bound : ∀ j < n+1, c j < R := fun j hj =>
      lt_of_le_of_lt (Nat.le_mul_of_pos_right (c j) (Nat.one_le_pow j 2 (by decide)))
        (digit_bound small j (by omega))
    have eq := extract R pos (n+1) c bound d (by omega)
    have val : _root_.Alias29.Radix.encode R (n+1) c = Packed.value L R 0 := (h R).symm
    rw [val,unpackAt] at eq
    exact eq
  constructor
  · intro d e hd he
    rw [narrow d hd]
    have bound : ∀ j < (n+1)^2, splitValue n c j < R := by
      intro j _
      unfold splitValue
      dsimp only
      split
      · rename_i hj
        exact lt_of_le_of_lt (Nat.mul_le_mul_left _ (choose_le _ _)) (digit_bound small _ hj)
      · exact pos
    have z := (slotEq n d e hd he).2.2
    have eq := extract R pos ((n+1)^2) (splitValue n c) bound (slot n d e) z
    rw [unpackAt,split_encode,← h (R+R^(n+1)),← join_vars L hs,split_slot n d e c hd he] at eq
    exact eq
  · intro d hd hlen
    rw [narrow d hd,zero d hlen]

theorem pool_shape (u b n k r : ℕ) (hr : k+r ≤ n) :
    (Packed.pool u b n k r).length = n-k ∧
    ∀ j ∈ Packed.pool u b n k r, j true = j false := by
  constructor
  · simp only [Packed.pool,List.length_append,List.length_replicate]
    omega
  · intro j hj
    simp only [Packed.pool,List.mem_append,List.mem_replicate] at hj
    rcases hj with ⟨_,rfl⟩ | ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> rfl

def rowSum (F : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => rowSum F j + F j

theorem plus_assoc (x y z : Cell) : add (add x y) z = add x (add y z) := by
  cases x <;> cases y <;> cases z <;> simp [add,Nat.add_assoc]

theorem plus_comm (x y : Cell) : add x y = add y x := by
  cases x <;> cases y <;> simp [add,Nat.add_comm]

theorem plus_left (x y z : Cell) : add x (add y z) = add y (add x z) := by
  rw [← plus_assoc, plus_comm x y, plus_assoc]

theorem scale_sum (a : ℕ) (x y : Cell) :
    times a (add x y) = add (times a x) (times a y) := by
  by_cases h : a=0
  · subst a; rfl
  cases x <;> cases y <;> simp [add,times,h,Nat.mul_add]

theorem sum_scale (a b : ℕ) (x : Cell) :
    times (a+b) x = add (times a x) (times b x) := by
  by_cases ha : a=0
  · subst a
    rw [Nat.zero_add,plus_comm,show times 0 x = some 0 from rfl, Roll.add_zero]
  by_cases hb : b=0
  · subst b
    rw [Nat.add_zero,show times 0 x = some 0 from rfl, Roll.add_zero]
  cases x <;> simp [add,times,ha,hb,Nat.add_mul]

theorem sum_linear (f : ℕ → ℕ) (x : Cell) (m : ℕ) :
    times (rowSum f m) x = series (fun j => times (f j) x) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [rowSum,sum_scale,ih,series]

theorem series_scale (a : ℕ) (f : ℕ → Cell) (m : ℕ) :
    times a (series f m) = series (fun j => times a (f j)) m := by
  induction m with
  | zero => simp [series,times]
  | succ m ih => rw [series,scale_sum,ih,series]

theorem series_add (f g : ℕ → Cell) (m : ℕ) :
    add (series f m) (series g m) = series (fun j => add (f j) (g j)) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [series]
    rw [← ih]
    simp only [plus_assoc,plus_comm,plus_left]

theorem series_empty (m : ℕ) : series (fun _ => some 0) m = some 0 := by
  induction m with
  | zero => rfl
  | succ m ih => rw [series,ih,Roll.add_zero]

theorem series_swap (F : ℕ → ℕ → Cell) (m l : ℕ) :
    series (fun j => series (F j) l) m =
      series (fun e => series (fun j => F j e) m) l := by
  induction m with
  | zero => simp only [series,series_empty]
  | succ m ih =>
    rw [series,ih,series_add]
    simp only [series]

theorem series_congr {m : ℕ} {f g : ℕ → Cell} (h : ∀ j, j < m → f j = g j) :
    series f m = series g m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [series,series,ih (fun j hj => h j (by omega)),h m (by omega)]

def three (G : Gain) (o : Bool) (s : ℕ) := G o 0 s + G o 1 s + G o 2 s

theorem reorder (h a b c d e f : Cell) :
    add (add (add (add (add (add h a) b) c) d) e) f =
      add (add h (add (add a c) e)) (add (add b d) f) := by
  simp only [plus_comm,plus_left]

theorem group_tags (G : Gain) (S : Bool → ℕ → Cell) (m : ℕ) :
    series (fun j => times (_root_.Alias29.PairLite.flat G j)
      (cellAt (fun o _ s => S o s) j)) (m*6) =
    series (fun j => times (three G (decide (j%2=1)) (j/2))
      (S (decide (j%2=1)) (j/2))) (m*2) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [Nat.succ_mul,series,ih]
    simp only [_root_.Alias29.PairLite.flat,cellAt,three,sum_scale]
    have rem (j : ℕ) : (m*6+j)%2 = j%2 := by omega
    have d6 (j : ℕ) : (m*6+j)/6 = m+j/6 := by omega
    have d2 (j : ℕ) : (m*2+j)/2 = m+j/2 := by omega
    simp only [rem,d6,d2,Nat.mul_add_mod_self_right,Nat.mul_mod_left,
      show m*6%2 = 0 by omega,Nat.mul_div_cancel _ (by decide : 0 < 6),
      Nat.mul_div_cancel _ (by decide : 0 < 2),Nat.reduceMod,Nat.reduceDiv,Nat.add_zero]
    exact reorder _ _ _ _ _ _ _

def combine (A : Deck) (N k d : ℕ) (i o : Bool) (s : ℕ) :=
  rowSum (fun e =>
    d.choose e * three (atCell A N k e (d-e) i) o s) (d+1)

def entries (A : Deck) (N k d : ℕ) (i : Bool) :=
  Sparse.Roll.schedule (fun j => combine A N k d i (decide (j%2=1)) (j/2)) ((k+d+1)*2)

def applyTo (S : Bool → ℕ → Cell) : List (ℕ × ℕ) → Cell
  | [] => some 0
  | (v,j)::xs => fuse (applyTo S xs) v (S (decide (j%2=1)) (j/2))

def slice (A : Deck) (N k d : ℕ) (i : Bool) (S : Bool → ℕ → Cell) :=
  applyTo S (entries A N k d i)

theorem applyTo_eq (S : Bool → ℕ → Cell) (F : ℕ → ℕ) (m : ℕ) :
    applyTo S (Sparse.Roll.schedule F m) = series (fun j =>
      times (F j) (S (decide (j%2=1)) (j/2))) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Sparse.Roll.schedule,series]
    by_cases h : F m = 0
    · rw [if_pos h,ih,h]
      exact (Roll.add_zero _).symm
    · rw [if_neg h,applyTo,ih,fuse_eq _ _ _ h]

theorem slice_eq (A : Deck) (N k d : ℕ) (i : Bool) (S : Bool → ℕ → Cell) :
    slice A N k d i S =
    series (fun e => times (d.choose e)
      (contract A N k e (d-e) i (fun o _ s => S o s))) (d+1) := by
  rw [slice,entries,applyTo_eq]
  simp only [combine,sum_linear,times_mul]
  rw [series_swap (fun j e => times (d.choose e)
    (times (three (atCell A N k e (d-e) i) (decide (j%2=1)) (j/2))
      (S (decide (j%2=1)) (j/2)))) ((k+d+1)*2) (d+1)]
  apply series_congr
  intro e he
  rw [contract,Nat.add_sub_of_le (Nat.le_of_lt_succ he),group_tags,series_scale]

def weight (u b n k : ℕ) (L : List Packed.Pair) (d : ℕ) :=
  coeff L d * (den u b ^ (n-d) * (16*Paths.radix b)^(n-(k+d)))

theorem pool_row (u b n N k : ℕ) (L : List Packed.Pair)
    (hl : L.length ≤ n) (hs : ∀ j ∈ L, j true = j false)
    (A : Deck) (i : Bool) (S : ℕ → Bool → ℕ → Cell) (d : ℕ) (hd : d ≤ n) :
    row u b n k L
      (fun e l => contract A N k e l i (fun o _ s => S (k+(e+l)) o s)) d =
    times (weight u b n k L d) (slice A N k d i (S (k+d))) := by
  rw [row,weight,slice_eq]
  simp only [times_mul,series_scale]
  apply series_congr
  intro e he
  have h : e ≤ d := Nat.le_of_lt_succ he
  rw [(coeff_spec n L hl hs).1 d e hd h,Nat.add_sub_of_le h,Nat.add_assoc k e (d-e),
    Nat.add_sub_of_le h]
  simp only [← times_mul]
  congr 1
  ac_rfl

theorem truncate (f : ℕ → Cell) (m l : ℕ) (le : m ≤ l)
    (z : ∀ j, m ≤ j → j < l → f j = some 0) :
    series f m = series f l := by
  induction l with
  | zero =>
    have : m=0 := by omega
    rw [this]
  | succ l ih =>
    by_cases h : m = l+1
    · rw [h]
    · rw [series,z l (by omega) (by omega),Roll.add_zero]
      exact ih (by omega) (fun j h₁ h₂ => z j h₁ (by omega))

def pool (u b n N : ℕ) (A : Deck) (P : PartialPage) (k r : ℕ) (i : Bool) (cut : ℕ) :=
  Sparse.Roll.put k fun k => Sparse.Roll.put r fun r => Sparse.Roll.put cut fun cut =>
  let L := Packed.pool u b n k r
  let start := min (n+1) cut
  evalTerms (fun j => weight u b n k L (start+j))
    (fun j => Sparse.Roll.put (start+j) fun d => flag i fun i =>
      Sparse.Roll.put (k+d) fun m =>
        slice A N k d i (fun o s => P.other o s (min (n-s) (r+(m-s)))))
    (n-k+1-start)

theorem pool_eq (u b n N : ℕ) (A : Deck) (P : PartialPage) (k r : ℕ)
    (i : Bool) (cut : ℕ) (hr : k+r ≤ n) :
    pool u b n N A P k r i cut = poolCost u b n N A P k r i cut := by
  obtain ⟨hlen,hs⟩ := pool_shape u b n k r hr
  let L := Packed.pool u b n k r
  have hl : L.length ≤ n := hlen.le.trans (Nat.sub_le _ _)
  let c := min (n+1) cut
  let S := fun m o s => P.other o s (min (n-s) (r+(m-s)))
  simp only [pool,Sparse.Roll.put_eq,flag_eq,terms_eq,poolCost,segment,min_self,← min_assoc]
  trans series (fun j => times (weight u b n k L (c+j))
    (slice A N k (c+j) i (S (k+(c+j))))) (n+1-c)
  · apply truncate _ _ _ (by omega)
    intro j hj hu
    have small : c+j ≤ n := by omega
    have large : L.length < c+j := by change (Packed.pool u b n k r).length < _; omega
    rw [weight,(coeff_spec n L hl hs).2 (c+j) small large,zero_mul]
    rfl
  · apply series_congr
    intro j hj
    exact (pool_row u b n N k L hl hs A i S (c+j) (by omega)).symm

def shared (u b n N : ℕ) (A : Deck) (C : Switches) (P : PartialPage) : PartialPage where
  kept i w := if w.k+w.x+w.y+w.z ≤ n then
    raiseValue (Packed.scale u b n 1)
      (add (Roll.fine u b n N A P w i (C b i w)) (pool u b n N A P w.k (w.x+w.y+w.z) i (C b i w)))
    else none
  other i k r := if k+r ≤ n then
    raiseValue (Packed.scale u b n 1) (pool u b n N A P k r i 0) else none

theorem shared_eq : shared = Higher.advance := by
  funext u b n N A C P
  unfold shared Higher.advance
  congr 1
  · funext i w
    split
    · rename_i h
      rw [pool_eq _ _ _ _ _ _ _ _ _ _ (by omega)]
      simp only [Roll.fine,Roll.batch_eq,Roll.put_eq,Roll.common_eq,detailCost,move,Packed.detail]
    · rfl
  · funext i k r
    split
    · rename_i h
      rw [pool_eq _ _ _ _ _ _ _ _ _ _ h]
    · rfl

variable (u n N : ℕ) (A : ℕ → Deck) (C : Switches) (b v : ℕ) (P : PartialPage)

def fast : ℕ → PartialPage
  | 0 => remember P
  | d+1 =>
    let j := b-(d+1)
    remember (pad (shared u j n N (A j) C
      (raisePage (fast d))) v)

theorem fast_eq (d : ℕ) : fast u n N A C b v P d = Sparse.Roll.run u n N A C b v P d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [fast,Sparse.Roll.run,ih,shared_eq]

#print axioms fast_eq

def stage (u n N v b : ℕ) (A : Deck) (C : Switches) (P : PartialPage) :=
  remember (pad (shared u b n N A C (raisePage P)) v)

def seven (u n N : ℕ) (A : ℕ → Deck) (C : Switches) (v : ℕ) (P : PartialPage) :=
  let p₇ := remember P
  let p₆ := stage u n N v 6 (A 4) C p₇
  let p₅ := stage u n N v 5 (A 4) C p₆
  let p₄ := stage u n N v 4 (A 4) C p₅
  let p₃ := stage u n N v 3 (A 4) C p₄
  let p₂ := stage u n N v 2 (A 4) C p₃
  let p₁ := stage u n N v 1 (A 1) C p₂
  stage u n N v 0 (A 0) C p₁

theorem seven_eq (h₂ : A 2 = A 4) (h₃ : A 3 = A 4) (h₅ : A 5 = A 4) (h₆ : A 6 = A 4) :
    seven u n N A C v P = Sparse.Roll.run u n N A C 7 v P 7 := by
  rw [← fast_eq]
  simp only [seven,stage,fast,h₂,h₃,h₅,h₆]

#print axioms seven_eq

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sparse.Blend
