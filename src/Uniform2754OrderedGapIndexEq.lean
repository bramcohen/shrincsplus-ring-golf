import Uniform2754OrderedGapIndex
import Uniform2754OrderedGapBookEq
import Uniform2754OrderedGapTerminalGroup

namespace Alias29.PairLite.Book
set_option maxHeartbeats 600000
set_option maxRecDepth 10000
variable (u b k ny : ℕ) (i : Bool) (m p r s : ℕ) (out hit : Bool) (c : ℕ)

theorem step (j : ℕ) : offset k (j+1) = offset k j + 4*(k+j+1)+2 := by
  unfold offset; ring

theorem increasing : StrictMono (offset k) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [step];omega

theorem position {j : ℕ} (hr : r < m) (lo : offset k r ≤ j) (hi : j < offset k (r+1)) :
    j < offset k m ∧ locate k j m = r := by
  have inc := (increasing k).monotone
  refine ⟨hi.trans_le (inc hr),?_⟩
  induction m with
  | zero => omega
  | succ n ih =>
    rw [locate]
    have t : offset k (r+1) ≤ offset k (n+1) := inc hr
    rw [if_neg (by omega)]
    by_cases h : r < n
    · exact ih h
    have hn : n=r := by omega
    subst n
    cases r with
    | zero => rfl
    | succ a => rw [locate,if_pos lo]

theorem port_range (hr : r < m) (hs : s ≤ k+r) :
    port k r s out hit < offset k m ∧ locate k (port k r s out hit) m = r := by
  apply position k m r hr
  · unfold port;omega
  rw [step]
  cases out <;> cases hit <;> simp [port] <;> omega

theorem last_range (hr : r < m) (h : c=2 ∨ c=3) :
    last k r c < offset k m ∧ locate k (last k r c) m = r := by
  apply position k m r hr
  · unfold last;omega
  rw [step]
  unfold last;omega

theorem item_port (hr : r < m) (hs : s ≤ k+r) :
    item u b k ny i m p (port k r s out hit) = lane u b k ny i r p out hit s := by
  have q := (port_range k m r s out hit hr hs).2
  simp only [item,q]
  have v : port k r s out hit - offset k r = 4*s+2*out.toNat+hit.toNat := by unfold port;omega
  rw [v]
  have a : 4*s+2*out.toNat+hit.toNat < 4*(k+r+1) := by
    cases out <;> cases hit <;> simp <;> omega
  rw [if_pos a]
  congr 1
  · cases out <;> cases hit <;> simp
    all_goals omega
  · cases out <;> cases hit <;> simp
    all_goals omega
  · cases out <;> cases hit <;> simp
    all_goals omega

theorem item_last (hr : r < m) (h : c=2 ∨ c=3) :
    item u b k ny i m p (last k r c) = terminal u b k ny i c r p := by
  have q := (last_range k m r c hr h).2
  simp only [item,q]
  rw [if_neg (by unfold last;omega)]
  congr 1
  unfold last;omega

theorem locate_lt {j : ℕ} (hj : j < offset k m) : locate k j m < m := by
  have le (a : ℕ) : locate k j a ≤ a := by
    induction a with
    | zero => exact le_rfl
    | succ a ih =>
      rw [locate]
      split <;> omega
  cases m with
  | zero => simp [offset] at hj
  | succ n =>
    rw [locate,if_neg (not_le.mpr hj)]
    exact Nat.lt_succ_of_le (le n)

#print axioms item_port
#print axioms item_last
end Alias29.PairLite.Book
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
noncomputable section
set_option maxHeartbeats 720000
set_option maxRecDepth 14000

private theorem binom (p j : ℕ) : PairLite.choose p j = p.choose j := by
  have f (a : ℕ) : PairLite.fac a = a.factorial := by
    induction a with
    | zero => rfl
    | succ i ih => rw [PairLite.fac,ih,Nat.factorial_succ]
  rw [PairLite.choose,RapidRank.fallLite,f,Nat.choose_eq_descFactorial_div_factorial]

theorem late_guard (ny t v : ℕ) : v * ny.choose t ≤ Book.late ny t v * 128^t := by
  by_cases e : ny < t
  · simp [Book.late,e,Nat.choose_eq_zero_of_lt e]
  rw [Book.late,if_neg e,Nat.mul_eq,binom]
  have d : 0 < 128^t := by positivity
  let q := v*ny.choose t
  change q ≤ (q+128^t-1)/128^t*128^t
  rw [mul_comm]
  have := Nat.mod_add_div (q+128^t-1) (128^t)
  have := Nat.mod_lt (q+128^t-1) d
  omega

theorem late_limit {ny t v : ℕ} (hn : ny ≤ 128) : Book.late ny t v ≤ v := by
  have d : 0 < 128^t := by positivity
  have h (j : ℕ) : ny.descFactorial j ≤ 128^j := by
    induction j with
    | zero => simp
    | succ a ih =>
      rw [Nat.descFactorial_succ,pow_succ']
      exact Nat.mul_le_mul (by omega) ih
  have e : ny.choose t ≤ 128^t := by
    rw [Nat.choose_eq_descFactorial_div_factorial]
    exact (Nat.div_le_self _ _).trans (h t)
  by_cases bad : ny < t
  · simp [Book.late,bad]
  rw [Book.late,if_neg bad,Nat.mul_eq,binom]
  change (v*ny.choose t+128^t-1)/128^t ≤ v
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul d,Nat.succ_mul]
  have := Nat.mul_le_mul_left v e
  omega

def fresh (w : Paired.Window) := w.y - Arrival.bit w.ty

variable {u n m r p t a s : ℕ} {b : Fin 11} {i : Bool} {w : Paired.Window}

theorem whole_item (hu : Width u) (ha : a < 11) (hr : r < m) (hp : p ≤ r)
    (hs : s ≤ w.k+r) (hn : w.k+r ≤ n) (lim : w.k+r ≤ 24) (out hit : Bool) :
    latePart u a w (r-p) * fullKernel u a n w.k i (out,hit) s p (r-p) ≤
    Directed.kernel p (Book.item u a w.k (fresh w) i m p (Book.port w.k r s out hit)) := by
  rw [Book.item_port _ _ _ _ _ _ _ _ _ _ _ hr hs,Book.lane,if_pos hp]
  exact latePart_bound hu ha w (book_whole _ _ _ _ _ _ _ _ _ _ (by omega) (hs.trans hn)
    (by omega)) (late_guard _ _ _)

theorem short_early (hu : Width u) {c j : ℕ} (hc : c < 2) :
    bandRate n u b c i w j p t ≤
      Directed.kernel p (Book.early u b.val w.k (fresh w) i j c p t) := by
  rw [bandRate,Book.early]
  split
  · exact latePart_bound hu b.isLt w (book_short _ _ _ _ _ _ _ _ (by omega)) (late_guard _ _ _)
  simp [Directed.kernel]

theorem short_last (hu : Width u) (hr : r < m) {c : ℕ} (hc : c=2 ∨ c=3) :
    lateRate n u b c i w r p ≤
      Directed.kernel p (Book.item u b.val w.k (fresh w) i m p (Book.last w.k r c)) := by
  rw [Book.item_last _ _ _ _ _ _ _ _ _ hr hc,lateRate,Book.terminal]
  split
  · exact latePart_bound hu b.isLt w (book_short _ _ _ _ _ _ _ _ (by omega)) (late_guard _ _ _)
  simp [Directed.kernel]
def Within (u b k : ℕ) (i : Bool) (m : ℕ) : Prop :=
  ∀ p < m, ∀ t < m-p,
    (∀ c < 4, Book.endAt u b c k p t i ≤ 2^64) ∧
    (∀ o h, ∀ j ≤ k+p+t, Book.whole u b k p t i o h j ≤ 2^64)

theorem short_size {k ny : ℕ} (hn : ny ≤ 128) (hw : Within u a k i m)
    {j c : ℕ} (hc : c < 2) (hp : p < m) (ht : t < m-p) :
    Book.early u a k ny i j c p t ≤ 2^64 := by
  rw [Book.early]
  split
  · exact (late_limit hn).trans ((hw p hp t ht).1 c (by omega))
  exact Nat.zero_le _

theorem item_size {k ny j : ℕ} (hn : ny ≤ 128) (hw : Within u a k i m)
    (hp : p < m) (hj : j < Book.offset k m) :
    Book.item u a k ny i m p j ≤ 2^64 := by
  let r := Book.locate k j m
  have hr : r < m := Book.locate_lt k m hj
  have hi : j < Book.offset k (r+1) := by
    by_contra! h
    have e (l : ℕ) (hl : r+1 ≤ l) : r+1 ≤ Book.locate k j l := by
      induction l with
      | zero => omega
      | succ l ih =>
        rw [Book.locate]
        split
        · exact hl
        rename_i h'
        apply ih
        by_contra! bad
        have el : l=r := by omega
        subst l
        exact h' h
    have : r+1 ≤ r := e m hr
    omega
  rw [Book.step] at hi
  simp only [Book.item]
  split
  · rename_i h
    rw [Book.lane]
    split
    · rename_i hp'
      change p ≤ r at hp'
      change j - Book.offset k r < 4*(k+r+1) at h
      exact (late_limit hn).trans ((hw p hp (r-p) (by omega)).2 _ _
        ((j-Book.offset k r)/4) (by omega))
    exact Nat.zero_le _
  rw [Book.terminal]
  split
  · rename_i hp'
    change p ≤ r at hp'
    exact (late_limit hn).trans ((hw p hp (r-p) (by omega)).1
      (2+(j-Book.offset k r-4*(k+r+1))) (by omega))
  exact Nat.zero_le _
#print axioms item_size
#print axioms whole_item
#print axioms short_early
#print axioms short_last
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
