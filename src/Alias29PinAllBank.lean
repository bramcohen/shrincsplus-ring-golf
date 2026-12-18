import Alias29PinAllCore
namespace Alias29.FastEnd
inductive Book where
  | line (k j d z v : Nat)
  | fork (cut : Nat) (l r : Book)
namespace Book
def valid : Book → Prop
  | line k j d z v => evaluate k j 9 d 1+1 = (z:Int) ∧ evaluate k j 9 d z = (v:Int)
  | fork _ l r => valid l ∧ valid r
def read (k j d : Nat) : Book → Nat × Nat
  | line a b c z v =>
    if k=a ∧ j=b ∧ d=c then (z,v)
    else
      let t := (evaluate k j 9 d 1+1).toNat
      (t,(evaluate k j 9 d t).toNat)
  | fork u l r => if (k*29+j)*5+d < u then read k j d l else read k j d r
theorem readEq (k j d : Nat) (t : Book) (h : valid t) :
    read k j d t =
      ((evaluate k j 9 d 1+1).toNat,(evaluate k j 9 d (evaluate k j 9 d 1+1).toNat).toNat) := by
  induction t with
  | line a b c z v =>
    rw [valid] at h
    rw [read]
    split
    · next e =>
        obtain ⟨rfl,rfl,rfl⟩ := e
        rw [h.1,Int.toNat_natCast,h.2,Int.toNat_natCast]
    rfl
  | fork u l r il ir =>
    rw [valid] at h
    rw [read,il h.1,ir h.2,ite_self]
end Book
end Alias29.FastEnd
