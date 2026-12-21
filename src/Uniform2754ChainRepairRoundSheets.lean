import Uniform2754ChainRepairRoundFast

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
open _root_.Alias29

/-- The low 42 bits hold the rounded significand, followed by the binary shift. -/
def expand42 (x : Nat) := (x%2^42) <<< (x >>> 42)

def read42 (P : Nat → Nat) : Sheet := fun k h =>
  expand42 ((P k >>> (52*h)) % 2^52)

def verify (F X : Sheet) (lo len : Nat) :=
  sweep (fun t =>
    let n := lo+t
    sweep (fun k => Nat.ble (F k (n-k)) (X k (n-k))) (n+1)) len

def Interval (F X : Sheet) (lo hi : Nat) :=
  ∀ k h, lo ≤ k+h → k+h < hi → F k h ≤ X k h

theorem checked {F X : Sheet} {lo hi : Nat} (p : verify F X lo (hi-lo) = true) :
    Interval F X lo hi := by
  intro k h a b
  have t := swept p (k+h-lo) (by omega)
  dsimp only at t
  rw [show lo+(k+h-lo)=k+h by omega] at t
  have v := Nat.le_of_ble_eq_true (swept t k (by omega))
  simpa using v

theorem Interval.join {F X : Sheet} {lo mid hi : Nat}
    (a : Interval F X lo mid) (b : Interval F X mid hi) : Interval F X lo hi := by
  intro k h l r
  by_cases p : k+h<mid
  · exact a k h l p
  · exact b k h (by omega) r

theorem Interval.bound {F X : Sheet} {q k h : Nat}
    (p : Interval F X 0 (q+1)) (e : k+h ≤ q) : F k h ≤ X k h :=
  p k h (Nat.zero_le _) (Nat.lt_succ_of_le e)

def front (a b c d e : Sheet) : Profile := fun i l m =>
  match m with
  | 0 => a i l
  | 1 => b i l
  | 2 => c i l
  | 3 => d i l
  | _ => e i l

theorem frontLe (A : Banks) (q : Nat) (a b c d e : Sheet)
    (ha : Interval (A.fast 0) a 0 (q+1)) (hb : Interval (A.fast 1) b 0 (q+1))
    (hc : Interval (A.fast 2) c 0 (q+1)) (hd : Interval (A.fast 3) d 0 (q+1))
    (he : Interval (A.fast 4) e 0 (q+1)) :
    ∀ i l, i+l ≤ q → ∀ m, m ≤ 4 → total (A.back m) i l ≤ front a b c d e i l m := by
  intro i l h m hm
  apply Nat.le_trans (fastLe _ _ _ _)
  match m with
  | 0 => exact ha.bound h
  | 1 => exact hb.bound h
  | 2 => exact hc.bound h
  | 3 => exact hd.bound h
  | 4 => exact he.bound h
  | _+5 => omega

end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Coins.Rounded
