import Uniform2754ChainCompactFullWidened
import Mathlib.Tactic.Eval
namespace Uniform2754.ChainCompact.Full.Prepared
open _root_.Alias29.Integer
set_option maxHeartbeats 650000
set_option maxRecDepth 13000
set_option exponentiation.threshold 200000

abbrev Item := ℕ × ℕ × ℕ × ℕ × ℕ
abbrev Directory := ℕ → ℕ → ℕ → ℕ → List Item

def raw (o : Mix.Outcome) : Item :=
  let e : Cell.Entry := ⟨0,1,o.raw,0,0⟩
  (o.a,o.b,Cell.mass e,Cell.fixed e,digits (fun i => Cell.coeff e (11-i)) 12)

def make (blob : Blob) (j k r m : ℕ) :=
  (End.cells (k+m) (blob j k r m)).map raw

def Good (blob : Blob) (db : Directory) := ∀ j k r m, db j k r m = make blob j k r m

def cost (p : Page.Store) (q b k x y m : ℕ) (high : Bool) (o : Item) :=
  let d : Mix.State := ⟨k+m-o.1-o.2.1,y+o.2.1,o.1,x,0⟩
  let tag := Page.tag p q (b+1) d high
  let e : Cell.Entry := ⟨m,1,0,tag,p.shape (b+1) d.k (slot tag)⟩
  let v := Cell.decoded e
  let mean := v%B
  o.2.2.1 * mean + B*(o.2.2.2.1 * mean * Cell.rep 65 +
    lane (18-m) o.2.2.2.2 (padded v))

def run (p : Page.Store) (q b k x y m : ℕ) (high : Bool) : List Item → ℕ
  | [] => 0
  | o :: os => cost p q b k x y m high o + run p q b k x y m high os

theorem batch_eq (p : Page.Store) (q b k x y m : ℕ) (high : Bool) (os : List Mix.Outcome) :
    run p q b k x y m high (os.map raw) =
      Cell.batch (os.map (Batch.edge p q b k x y m high)) := by
  induction os with
  | nil => rfl
  | cons o os ih =>
    rw [List.map_cons,List.map_cons,run,Cell.batch,ih]
    rfl

def vector (db : Directory) (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (t l r : ℕ) (high : Bool) :=
  if b=10 then Vector.vector blob p q u b s t l r high
  else Small.Widen.fast (run p q b s.k s.x s.y (t+l) high
    (db (Small.Packed.shape u b) s.k r (t+l)))

theorem eq (db : Directory) (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (t l r : ℕ) (high : Bool) (good : Good blob db) :
    vector db blob p q u b s t l r high = Vector.vector blob p q u b s t l r high := by
  refine Eq.trans ?_ (Widened.eq blob p q u b s t l r high)
  by_cases z : b=10
  · simp only [vector,Widened.vector,z,if_true]
  · simp only [vector,Widened.vector,z,if_false,good _ _ _ _,make,batch_eq,Batch.entries]

def amount (db : Directory) (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (t l : ℕ) (boost high : Bool) :=
  Vector.choose (fun r => vector db blob p q u b s t l r high) l boost

theorem amount_eq (db : Directory) (blob : Blob) (p : Page.Store) (q u b : ℕ) (s : Mix.State)
    (t l : ℕ) (boost high : Bool) (hk : s.k+t+l ≤ 8) (hm : t+l ≤ 4) (good : Good blob db) :
    amount db blob p q u b s t l boost high = Vector.pack
      (fun i => Batch.amount blob p q u b s i t l boost high) :=
  Vector.choose_eq (fun r => vector db blob p q u b s t l r high)
    (fun r i => Batch.fastRole blob p q u b s i t l r high) l boost
    (fun r => (eq db blob p q u b s t l r high good).trans
      (Vector.vector_eq blob p q u b s t l r high hk hm))
    (fun r => Vector.fast_lt blob p q u b s t l r high hk)

#print axioms amount_eq
end Uniform2754.ChainCompact.Full.Prepared
