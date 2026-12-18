import FlowKernel
import FlowMap
namespace Short2755.Primary.Trio.Track.Block.Flow
open Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

abbrev Before := State × ℕ
abbrev Between := Middle × ℕ
variable (c : Table) (q : ℕ) (b : Bool)

def links (t : ℕ) (v : Row Before) : Row Between :=
  push c.scale b v (fun a => activeRows q t a.1)
    (fun a r => (mid q t a.1 r,a.2)) (fun a r => c.link b t a.1 r)

def shifts (t : ℕ) (v : Row Between) : Row Before :=
  push c.scale b v (fun m => range (m.1.k+m.1.r+1) ×ˢ digits b)
    (fun m p => (advance t m.1 p.1,min 242 (m.2+p.2)))
    (fun m p => c.shift b t m.1.k m.1.r p.1 p.2)

def move (t : ℕ) (v : Row Before) := shifts c b t (links c q b t v)

def amountAt (n t : ℕ) (v : Row Before) :=
  read c.scale v (fun a => future c q b n t a.1 a.2)

def partialAt (n t : ℕ) (v : Row Between) :=
  read c.scale v (fun a => nextCost c q b n t a.1 a.2)

theorem linkStep (n t : ℕ) (h : n+t=13) (v : Row Before) :
    direction b (amountAt c q b (n+1) t v) (partialAt c q b n t (links c q b t v)) := by
  have e : (fun a : Before => future c q b (n+1) t a.1 a.2) =
      fun a => ∑ r ∈ activeRows q t a.1, decode c.scale (c.link b t a.1 r) *
        nextCost c q b n t (mid q t a.1 r) a.2 :=
    funext fun _ => expand _ _ _ _ _ _ _ h
  rw [amountAt,e]
  exact pushBound _ _ v c.positive (fun a => activeRows q t a.1)
    (fun a r => (mid q t a.1 r,a.2)) (fun a r => c.link b t a.1 r)
    (fun m => nextCost c q b n t m.1 m.2) (fun _ => nextNN _ _ _ _ _ _ _)

theorem shiftStep (n t : ℕ) (v : Row Between) :
    direction b (partialAt c q b n t v) (amountAt c q b n (t+1) (shifts c b t v)) := by
  have e (a : Between) : nextCost c q b n t a.1 a.2 =
      ∑ p ∈ range (a.1.k+a.1.r+1) ×ˢ digits b,
        decode c.scale (c.shift b t a.1.k a.1.r p.1 p.2) *
          future c q b n (t+1) (advance t a.1 p.1) (min 242 (a.2+p.2)) := by
    rw [sum_product]
    rfl
  rw [partialAt,funext e]
  exact pushBound _ _ v c.positive (fun m => range (m.1.k+m.1.r+1) ×ˢ digits b)
    (fun m p => (advance t m.1 p.1,min 242 (m.2+p.2)))
    (fun m p => c.shift b t m.1.k m.1.r p.1 p.2)
    (fun a => future c q b n (t+1) a.1 a.2) (fun _ => futureNN _ _ _ _ _ _ _)

theorem shiftLink (n t : ℕ) (h : n+t=13) (v : Row Before) :
    direction b (amountAt c q b (n+1) t v) (amountAt c q b n (t+1) (move c q b t v)) :=
  compose _ _ _ _ (linkStep c q b n t h v) (shiftStep c q b n t _)
#print axioms shiftLink
end
end Short2755.Primary.Trio.Track.Block.Flow
