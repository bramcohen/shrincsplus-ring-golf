import Uniform2754OrderedGapBook
import Uniform2754OrderedGapMoments
import Uniform2754OrderedGapShortTerminal
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
open Contacts Paths Finset Batch Prefix.Mixed _root_.Alias29
open _root_.Uniform2754.Small.Packed.Columns
open scoped Classical
noncomputable section
set_option maxHeartbeats 750000
set_option maxRecDepth 13000

private theorem rounded_ge (v d : ℕ) (hd : 0 < d) :
    v ≤ PairLite.Book.rounded v d * d := by
  change v ≤ (v+d-1)/d*d
  rw [mul_comm]
  have h := Nat.mod_add_div (v+d-1) d
  have t := Nat.mod_lt (v+d-1) hd
  omega

private theorem choose_lite (p j : ℕ) : PairLite.choose p j = p.choose j := by
  have f (a : ℕ) : PairLite.fac a = a.factorial := by
    induction a with
    | zero => rfl
    | succ i ih => rw [PairLite.fac,ih,Nat.factorial_succ]
  rw [PairLite.choose,RapidRank.fallLite,f,Nat.choose_eq_descFactorial_div_factorial]

private theorem accumulate_eq (p t n : ℕ) (f : ℕ → ℕ → ℕ) :
    PairLite.Book.accumulate p t f n = ∑ j ∈ range n, p.choose j*f j (p-j+t) := by
  induction n with
  | zero => simp [PairLite.Book.accumulate]
  | succ j ih =>
    rw [PairLite.Book.accumulate,choose_lite,ih,sum_range_succ];rfl

theorem book_guard (b k p t : ℕ) (f : ℕ → ℕ → ℕ) :
    Forward.folded (fun x y => (f x y:ℤ)) p t * 2^61 ≤
      PairLite.Book.price b k p t f * 32^p * 16^t * denominator b (k+p+t) := by
  have e : PairLite.Book.scale b k p t = 32^p * 16^t * denominator b (k+p+t) := rfl
  have h : 0 < radix b := (limits b).1
  have pos : 0 < PairLite.Book.scale b k p t := by rw [e];unfold denominator;positivity
  have hs (v : ℕ) : Nat.shiftLeft v 61 = v*2^61 := Nat.shiftLeft_eq _ _
  have g := rounded_ge (Nat.shiftLeft (PairLite.Book.accumulate p t f (p+1)) 61) _ pos
  simp only [Forward.folded,Int.toNat_natCast,PairLite.Book.price,hs,accumulate_eq,e,mul_assoc] at g ⊢
  exact g

theorem book_whole (u b n k p t : ℕ) (i out hit : Bool) (s : ℕ)
    (pop : k+p+t ≤ n) (hs : s ≤ n) (lim : k+p+t ≤ 24) :
    fullKernel u b n k i (out,hit) s p t ≤
      Directed.raw p t (PairLite.Book.whole u b k p t i out hit s) := by
  exact Suffix.kernel_bound _ _ _ _ _ _ _ _ pop hs lim
    (book_guard b k p t (fun x y => PairLite.Oriented.full u b k x y i out hit s))

theorem book_short (u : ℕ) (b : Fin 11) (c n k p t : ℕ) (i : Bool) (hc : c < 4) :
    shortKernel u n b c k i p t ≤ Directed.raw p t (PairLite.Book.endAt u b.val c k p t i) := by
  exact terminal_lite_bound b c u k i hc n
    (book_guard b.val k p t (fun x y => PairLite.Short.total u b.val c k x y i))
#print axioms book_whole
#print axioms book_short
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single
