import Uniform2754ChainCompactFullBill
import Uniform2754ChainCompactFullQuote
namespace Uniform2754.ChainCompact.Full.Batch
open Cell Uniform2754.Small ChainDetailed
set_option maxHeartbeats 1300000
set_option maxRecDepth 26000
set_option exponentiation.threshold 200000

def edge (p : Page.Store) (q b k x y m : ℕ) (high : Bool) (o : Mix.Outcome) : Entry :=
  let d : Mix.State := ⟨k+m-o.a-o.b,y+o.b,o.a,x,0⟩
  ⟨m,1,o.raw,Page.tag p q (b+1) d high,Page.shape p q (b+1) d high⟩

def entries (blob : Blob) (p : Page.Store) (q u b k x y m r : ℕ) (high : Bool) :=
  (End.cells (k+m) (blob (Packed.shape u b) k r m)).map (edge p q b k x y m high)

def fastRole (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (i t l r : ℕ) (high : Bool) :=
  if b=10 then role blob p q u b s i t l r high else
  Mix.fast (entries blob p q u b s.k s.x s.y (t+l) r high) i

theorem edge_eq (p : Page.Store) (q b : ℕ) (s : Mix.State) (t l i : ℕ)
    (high : Bool) (o : Mix.Outcome) :
    charge (edge p q b s.k s.x s.y (t+l) high o) i =
      pay o (t+l) i (Page.lane p q (b+1) (Mix.next s t l o) high) := by
  have e : edge p q b s.k s.x s.y (t+l) high o =
      ⟨t+l,1,o.raw,Page.tag p q (b+1) (Mix.next s t l o) high,
        Page.shape p q (b+1) (Mix.next s t l o) high⟩ := by
    simp only [Mix.next,edge,Nat.add_assoc]; rfl
  rw [e,pay_eq]
  conv_rhs => rw [Finset.sum_range_succ' (n:=12),add_comm,← Fin.sum_univ_eq_sum_range]
  by_cases h : i=0
  · simp only [charge,h,if_true,mass_eq,fixed,Cell.coeff,rawValue,Page.lane,
      ChainActive.lane,one_mul,add_mul,Finset.sum_mul]
  · simp only [charge,h,if_false,fixed,Cell.coeff,rawValue,Page.lane,
      ChainActive.lane,one_mul]

theorem role_eq (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (i t l r : ℕ) (high : Bool) (hi : i < 66) :
    fastRole blob p q u b s i t l r high = role blob p q u b s i t l r high := by
  by_cases h : b=10
  · simp only [fastRole,h,if_true]
  simp only [fastRole,h,if_false,Mix.fast_eq _ _ hi,entries,role]
  induction End.cells (s.k+(t+l)) (blob (Packed.shape u b) s.k r (t+l)) with
  | nil => rfl
  | cons o os ih =>
    rw [List.map_cons,List.map_cons,total,List.sum_cons,edge_eq p q b s t l,ih]

def amount (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (i t l : ℕ) (boost high : Bool) :=
  let R := fun r => fastRole blob p q u b s i t l r high
  if boost then 4*R 1 else if l=1 then Mix.spike (R 1) (R 2) (R 5) (R 6)
  else 4*4^l*R 0

def localPrice (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (i t l : ℕ) (boost : Bool) :=
  let v := amount blob p q u b s i t l boost
  let w := if b<2 ∨ b=10 then 0 else Page.cap q-s.k-s.x-s.y-(t+l)
  (32768*N u b)^(4-(t+l))*100^27 * End.line w (s.h-l) (v false) (v true)

def P (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (i l t : ℕ) :=
  if s.k+(t+l)>8 then 0 else if detailed q b s t l then
    localPrice blob p q u b s i t l false
  else 4^l*fee q u b s.k (t+l) (2*(s.x+s.y)+s.h-l)

def W (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (i : ℕ) :=
  if detailed q b s 1 0 then localPrice blob p q u b s i 1 0 true
  else 2*P blob p q u b s i 0 1

def prices (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (i : ℕ) :
    Selection.Prices := ⟨P blob p q u b s i, Z q u b s, W blob p q u b s i⟩


def test (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (i : ℕ)
    (high : Bool) :=
  Selection.test (rates q u b (A u b s.k) s) (prices blob p q u b s i)
    (if high then Page.span q b s else 0) (Page.lane p q b s high i)

theorem test_eq (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State) (i : ℕ)
    (high : Bool) (hi : i < 66) :
    test blob p q u b s i high = accepts blob p q u b s i high := by
  have amt (t l : ℕ) (a h : Bool) :
      amount blob p q u b s i t l a h = Full.amount blob p q u b s i t l a h := by
    simp only [amount, Full.amount, role_eq _ _ _ _ _ _ _ _ _ _ _ hi]
  have lp (t l : ℕ) (a : Bool) :
      localPrice blob p q u b s i t l a = Full.localPrice blob p q u b s i t l a := by
    simp only [localPrice, Full.localPrice, amt]
  have pc : P blob p q u b s i = Full.P blob p q u b s i := by
    funext l t
    simp only [P, Full.P, lp]
  simp only [test,accepts,prices,Full.prices,W,Full.W,lp,pc]

#print axioms test_eq
end Uniform2754.ChainCompact.Full.Batch
