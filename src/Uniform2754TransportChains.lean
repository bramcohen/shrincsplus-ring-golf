import Uniform2754TransportSubstitution
namespace Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2754.Calls
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 550
variable {K S : Type} (w : Layout K) (a : K → Accepted) (u : Setup K S)
  (x : K × Coord → Label) (U : Table)

def Reads : Prop := ∀ o, examined a o → w.reducedAt a u x U (w.read o) = changed a x o

private theorem steps_at {A : Type} (t : Chain A) (i : A) (v : Fin 8 → Label)
    (start : t.first i = v 7)
    (next : ∀ d : Fin 7, t.step d.val (v ⟨d.val+1,by omega⟩) = v ⟨d.val,by omega⟩)
    (d : Fin 8) : t.atDegree d.val i = v d := by
  suffices h : ∀ n : ℕ, ∀ j : Fin 8, 7 - j.val = n → t.atDegree j.val i = v j from h _ d rfl
  intro n
  induction n with
  | zero =>
    intro j hj
    have : j = 7 := Fin.ext (by simp; omega)
    subst j
    exact start
  | succ n ih =>
    intro j hj
    rw [Chain.chain _ _ (by omega)]
    have e := ih ⟨j.val+1,by omega⟩ (by simp; omega)
    exact (congrArg (t.step j.val) e).trans (next ⟨j.val,by omega⟩)

theorem transformed_q (reads : w.Reads a u x U) (k : K) (b c : Bool)
    (i : Quarter) (hi : i ∈ side ((a k).low b) c) (d : Fin 8) :
    (w.qchain U (u.base x) k b c).atDegree d.val i =
      value x (quarter a k b c d) (tok i) := by
  refine steps_at _ i (fun j => value x (quarter a k b c j) (tok i)) ?_ ?_ d
  · rw [quarter_val _ _ _ _ _ _ hi]
    exact reads (.nonce k b c i) hi
  · intro j
    have e := reads (.q k b c j i) hi
    change raw U (Wire.unary (w.pos k) 1 (w.qi k b c) j
      (encode (w.operand a u x (.step (w.pos k) 1 (w.qi k b c) j) (tok i)))) = _ at e
    rw [q_input] at e
    rw [quarter_val _ _ _ _ _ ⟨j.val,by omega⟩ hi]
    simp only [qchain,steps,dif_pos j.isLt]
    exact e

def halfAt (k : K) (b : Bool) (p : Half) (d : Fin 8) :=
  if h : 0 < d.val then value x (half a k b ⟨d.val-1,by omega⟩) p
  else ((a k).halves b).atDegree 0 p

theorem transformed_h (reads : w.Reads a u x U) (k : K) (b : Bool)
    (p : Half) (hp : p ∈ ((a k).low b).examined) (d : Fin 8) :
    (w.hchain U (u.base x) k b).atDegree d.val p = halfAt a x k b p d := by
  refine steps_at _ p (halfAt a x k b p) ?_ ?_ d
  · have e := reads (.pair k b p) hp
    change raw U (Wire.half (w.pos k) (w.hi k b)
      (encode (w.operand a u x (.child (w.pos k) (w.hi k b) false) (tok p.1)))
      (encode (w.operand a u x (.child (w.pos k) (w.hi k b) true) (tok p.2)))) = _ at e
    rw [c_input,c_input] at e
    have l : p.1 ∈ side ((a k).low b) false := (a k).quarter_mem hp false
    have r : p.2 ∈ side ((a k).low b) true := (a k).quarter_mem hp true
    rw [←w.transformed_q a u x U reads k b false p.1 l 0,
      ←w.transformed_q a u x U reads k b true p.2 r 0] at e
    change _ = value x (half a k b 6) p
    rw [half_val _ _ _ _ _ hp]
    exact e
  · intro j
    have e := reads (.h k b j p) hp
    change raw U (Wire.unary (w.pos k) 0 (w.hu k b) j
      (encode (w.operand a u x (.step (w.pos k) 0 (w.hu k b) j) p))) = _ at e
    rw [h_input] at e
    simp only [hchain,steps,dif_pos j.isLt,halfAt,Nat.zero_lt_succ,dif_pos,
      Nat.add_sub_cancel,Fin.eta]
    rw [e,changed]
    split
    · rename_i h
      rw [half_val _ _ _ _ _ hp]
      simp [Nat.sub_add_cancel h]
    · rfl

#print axioms transformed_h
end
end Uniform2754.Menu.Transport.QueueSite.Layout
-- probe orig032 1231
