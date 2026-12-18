import Alias29PinAllScalar
namespace Alias29.FastEnd
open FastRows
abbrev Function3 := Nat → Nat → Nat → Int
inductive Memo
  | put (k j d : Nat) (value : Int)
  | fork (pivot : Nat) (lo hi : Memo)
namespace Memo
def test (F : Function3) : Memo → Bool
  | put k j d v => F k j d == v
  | fork _ a b => test F a && test F b
def eval (F : Function3) (k j d : Nat) : Memo → Int
  | put x y z v => if k=x ∧ j=y ∧ d=z then v else F k j d
  | fork p a b => if (k*32+j)*32+d<p then eval F k j d a else eval F k j d b
def use (L : Memo) (F : Function3) : Function3 := fun k j d => eval F k j d L
theorem sound (L : Memo) (F : Function3) (h : L.test F=true) : L.use F = F := by
  induction L with
  | put x y z v =>
    simp only [test,beq_iff_eq] at h
    funext k j d
    rw [use,eval]
    split
    · next e =>
        obtain ⟨rfl,rfl,rfl⟩ := e
        exact h.symm
    rfl
  | fork p a b ia ib =>
    rw [test,Bool.and_eq_true] at h
    funext k j d
    rw [use,eval]
    change (if _ then a.use F k j d else b.use F k j d)=_
    rw [ia h.1,ib h.2,ite_self]
end Memo
def signF (n d _ : Nat) := signed n d
def withSign (S : Function3) (d n a b : Nat) : Int :=
  if a+b≤4 then S n d 0 * (bill a b * 1020^(4-(a+b)):Nat) else 0
def stageT (S : Function3) (d i l : Nat) :=
  total (fun a => total (fun b =>
    ((comb i a * comb l b : Nat):Int)*withSign S d (l-b) a b) (l+1)) (i+1)
def stageB (L : Book) (T : Function3) (z i l : Nat) :=
  total (fun j => ((comb l j * 32400^(l-j) : Nat):Int) *
    total (fun d => total (fun a => (take L i j d a:Int)*T (z+d) a (l-j)) (i+j+1)) 5) (l+1)
def stageF (L : Book) (B : Function3) (k h _ : Nat) :=
  total (fun j => (comb h j:Int) *
    total (fun d => total (fun a =>
      ((take L k j d a * 32400^(k+h-a):Nat):Int)*B d a (h-j)) (k+j+1)) 5) (h+1)
theorem finalMemo (L : Book) (s t b f : Memo)
    (hs : s.test signF=true)
    (ht : t.test (stageT (s.use signF))=true)
    (hb : b.test (stageB L (t.use (stageT (s.use signF))))=true)
    (hf : f.test (stageF L (b.use (stageB L (t.use (stageT (s.use signF))))))=true) :
    f.use (stageF L (b.use (stageB L (t.use (stageT (s.use signF)))))) =
      fun k h _ => full L k h := by
  rw [f.sound _ hf,b.sound _ hb,t.sound _ ht,s.sound _ hs]
  rfl
end Alias29.FastEnd
