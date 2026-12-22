import Uniform2754OrderedGapSeed
import Uniform2754OrderedGapReserve
import Uniform2754OrderedGapBookEq
import Uniform2754OrderedGapTopTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}



theorem initial_cover (n u cut : ℕ) (h : 0 < u) :
    CoveredBy n (root n u) (startingRows n cut (Replay.initial u n cut)) := by
  apply start_rows h
  intro k _
  rw [Replay.initial,book_choose_eq,Nat.mul_eq,Nat.mul_eq]
  exact book_rounded_ge _ _ (pow_pos h _)

theorem initial_size (n u cut k : ℕ) (h : 0 < u) (hk : k ≤ n) (hc : k ≤ cut) :
    Replay.initial u n cut k ≤ 2^102 := by
  have e : n.choose k * (u-1)^(n-k) ≤ u^n := by
    have t := single_le_sum (f:=fun j => (1:ℕ)^j * (u-1)^(n-j) * n.choose j)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hk))
    have z := add_pow (1:ℕ) (u-1) n
    simp only [Nat.cast_id] at z
    rw [Nat.succ_eq_add_one,←z,one_pow,one_mul,mul_comm,show 1+(u-1)=u by omega] at t
    exact t
  rw [Replay.initial,book_choose_eq,Nat.mul_eq,Nat.mul_eq,if_pos hc]
  change (n.choose k * (u-1)^(n-k) * 2^102 + u^n - 1)/u^n ≤ 2^102
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (pow_pos h n),Nat.succ_mul,mul_comm (2^102)]
  have p := Nat.mul_le_mul_right (2^102) e
  have pos := pow_pos h n
  omega

theorem advance_next (D m h : ℕ) (A : ℕ → ℕ) (hd : 0 < D) :
    Arrival.Advance D m h A (Replay.next D h A) := by
  refine ⟨le_rfl,fun p _ => ?_⟩
  rw [Replay.next,Nat.add_eq,Nat.mul_eq,Nat.mul_eq,add_mul]
  exact Nat.add_le_add_left (book_rounded_ge _ _ hd) _

def headRate (n u a : ℕ) (w : Paired.Window) :=
  Replay.heads (den u a) (num u a) (Arrival.unit u a) (n-w.k-w.x-w.y-w.z)
    (w.z-Arrival.bit w.tz) (Arrival.bit w.ty+Arrival.bit w.tz)

theorem head_rate (hu : Width u) (ha : a < 11) (n : ℕ) (w : Paired.Window) (p : ℕ) :
    headPart n u a w p ≤ Directed.head p (headRate n u a w p) := by
  have hd := (validUnit hu ha).1
  let D := den u a
  let l := Arrival.unit u a
  let f := Replay.extend D (num u a) Replay.first
  let g := Replay.extend D l (f (n-w.k-w.x-w.y-w.z))
  let h := Replay.extend D (4*l) (g (w.z-Arrival.bit w.tz))
  apply headPart_bound hu ha w
  exact Arrival.table_top (m:=p+1) n u a w f g h rfl
    (fun _ _ => advance_next _ _ _ _ hd) rfl (fun _ _ => advance_next _ _ _ _ hd)
    rfl (fun _ _ => advance_next _ _ _ _ hd) p (Nat.lt_succ_self _)

#print axioms initial_cover
#print axioms initial_size
#print axioms head_rate

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
