import Uniform2754ChainCompactFullAddressRun
import Alias29Chunk
namespace Uniform2754.ChainCompact.Full.Canonical
open _root_.Alias29.Integer Prepared Short2755.Primary.RootGame.Alias29.Paths
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option exponentiation.threshold 200000

def key (p : Page.Store) (q b k x y a c : ℕ) (high : Bool) :=
  let d : Mix.State := ⟨k-a-c,y+c,a,x,0⟩
  p.tags (b+1) (Address.addr q (b+1) d high) % 2^52

def cost (p : Page.Store) (q b k x y m : ℕ) (high : Bool) (o : Item) :=
  canon o.1 fun a => canon o.2.1 fun c =>
    let d := k+m-a-c
    canon (key p q b (k+m) x y a c high) fun tag =>
      Address.debit m tag (p.shape (b+1) d (slot tag)) o.2.2.1 o.2.2.2.1 o.2.2.2.2

theorem cost_eq (p : Page.Store) (q b k x y m : ℕ) (high : Bool) (o : Item) :
    cost p q b k x y m high o = Prepared.cost p q b k x y m high o := by
  rw [←Address.cost_eq]
  simp only [cost,key,canon_eq,Address.cost]

def run (p : Page.Store) (q b k x y m : ℕ) (high : Bool) : List Item → ℕ
  | [] => 0
  | o :: os => cost p q b k x y m high o + run p q b k x y m high os

theorem run_eq (p : Page.Store) (q b k x y m : ℕ) (high : Bool) (os : List Item) :
    run p q b k x y m high os = Prepared.run p q b k x y m high os := by
  induction os <;> simp only [run,Prepared.run,cost_eq, *]

#print axioms run_eq
end Uniform2754.ChainCompact.Full.Canonical
