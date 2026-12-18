import Uniform2754SmallDot
namespace Uniform2754.Small.Packed
open Finset Alias29.Radix
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 50000

abbrev R0 : ℕ := 2^600
abbrev U0 : ℕ := 2^244
abbrev M0 : ℕ := 2^256
abbrev Mass := ℕ → ℕ → ℕ → ℕ
abbrev Denom := ℕ → ℕ → ℕ

def raw (a : Mass) (d : Denom) (t : ℕ → ℕ) (k m : ℕ) :=
  rounded (a k m) t (k+m) (d k m)
def word (N : ℕ) (f : ℕ → ℕ) := totalN (fun j => f (N-j) * R0^j) (N+1)
def rowCheck (N p q T : ℕ) (f : ℕ → ℕ) : Bool :=
  (List.range (N+1)).all (fun i => decide (f i < R0)) &&
    check R0 M0 N (word N f) p q T

def block (n p q : ℕ) (a : Mass) (d : Denom) (T t : ℕ → ℕ) :=
  (List.range (n+1)).all fun k =>
    rowCheck (n-k) p q (T k) (raw a d t k)

def radii (n : ℕ) (a : Mass) (d : Denom) (t : ℕ → ℕ) (k : ℕ) :=
  read R0 U0 (n-k) (word (n-k) (raw a d t k))

theorem nonneg (n : ℕ) (a : Mass) (d : Denom) (t : ℕ → ℕ) (k i : ℕ) :
    0 ≤ radii n a d t k i := by
  unfold radii read
  split <;> positivity

variable {n p q : ℕ} {a : Mass} {d : Denom} {T t : ℕ → ℕ}

theorem price (hq : 0 < q) (good : block n p q a d T t = true) (k : ℕ) (hk : k ≤ n)
    (w : ℕ) (hw : w ≤ n-k) :
    selected ((p:ℚ)/q) 4 (n-k) w (radii n a d t k) ≤
      (T k:ℚ)/U0*(111/100)^w := by
  simp only [block,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,rowCheck,Bool.and_eq_true] at good
  exact checked (D:=U0) (by unfold U0; positivity) hq (good k hk).2 w hw

theorem mass (good : block n p q a d T t = true) (k : ℕ) (hk : k ≤ n)
    (m : ℕ) (hm : m ≤ n-k) (hd : 0 < d k m) :
    bill (a k m) t (k+m) (d k m) U0 ≤ radii n a d t k m := by
  simp only [block,List.all_eq_true,List.mem_range,Nat.lt_succ_iff,rowCheck,Bool.and_eq_true,
    decide_eq_true_eq] at good
  unfold radii read
  rw [if_pos hm,limb,←field,word,totalNeq]
  have h : ∀ j < n-k+1, raw a d t k (n-k-j) < R0 :=
    fun j _ => (good k hk).1 _ (Nat.sub_le _ _)
  rw [show (∑ i ∈ range (n-k+1),raw a d t k (n-k-i)*R0^i) =
      encode R0 (n-k+1) (fun i => raw a d t k (n-k-i)) from rfl,
      extract _ (by unfold R0; positivity) _ _ h _ (by omega),show n-k-(n-k-m)=m by omega]
  exact dot_bound _ _ _ _ _ hd (by unfold U0; positivity)

#print axioms price
#print axioms mass
end Uniform2754.Small.Packed
