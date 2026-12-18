import Uniform2754ChainCompactFullAddress
import Uniform2754ChainCompactFullPrepared
namespace Uniform2754.ChainCompact.Full.Address
open _root_.Alias29.Integer Prepared
set_option maxHeartbeats 1200000
set_option maxRecDepth 14000
set_option exponentiation.threshold 200000

def debit (m tag u a f z : ℕ) :=
  let mean := value 20 u tag 0
  let v := Cell.decoded ⟨m,1,0,tag,u⟩
  a*mean + B*(f*mean*Cell.rep 65 + (if z=0 then 0 else lane (18-m) z (padded v)))

theorem debit_eq (m tag u a f z : ℕ) :
    debit m tag u a f z =
    let v := Cell.decoded ⟨m,1,0,tag,u⟩
    let mean := v%B
    a*mean + B*(f*mean*Cell.rep 65 + lane (18-m) z (padded v)) := by
  have e : Cell.decoded ⟨m,1,0,tag,u⟩ = response 20 u tag := by
    rw [Cell.decoded,Cell.lift49_eq,inflate_eq,Cell.geom]
    rfl
  have g : response 20 u tag % B = value 20 u tag 0 :=
    response_read 20 u tag 0 (by decide) (by decide)
  by_cases h : z=0
  · simp [debit,h,e,g,lane]
  · simp only [debit,h,if_false,e,g]

def cost (p : Page.Store) (q b k x y m : ℕ) (high : Bool) (o : Item) :=
  let d : Mix.State := ⟨k+m-o.1-o.2.1,y+o.2.1,o.1,x,0⟩
  let tag := p.tags (b+1) (addr q (b+1) d high) % 2^52
  debit m tag (p.shape (b+1) d.k (slot tag)) o.2.2.1 o.2.2.2.1 o.2.2.2.2

theorem cost_eq (p : Page.Store) (q b k x y m : ℕ) (high : Bool) (o : Item) :
    cost p q b k x y m high o = Prepared.cost p q b k x y m high o := by
  simp only [cost,addr_eq,debit_eq,Page.tag,Page.code,Prepared.cost]

def run (p : Page.Store) (q b k x y m : ℕ) (high : Bool) : List Item → ℕ
  | [] => 0
  | o :: os => cost p q b k x y m high o + run p q b k x y m high os

theorem run_eq (p : Page.Store) (q b k x y m : ℕ) (high : Bool) (os : List Item) :
    run p q b k x y m high os = Prepared.run p q b k x y m high os := by
  induction os <;> simp only [run,Prepared.run,cost_eq, *]

#print axioms run_eq
end Uniform2754.ChainCompact.Full.Address
