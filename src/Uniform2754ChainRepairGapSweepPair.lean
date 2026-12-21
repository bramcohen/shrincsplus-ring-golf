import Uniform2754ChainRepairGapSweepMap
import Uniform2754ChainRepairGapSweepData

/-! Evaluate two payloads while sharing the same endpoint and row computations. -/
namespace Uniform2754.Packet.Sweep
open Tape
variable {α β : Type}

def both (u : Ops α) (v : Ops β) : Ops (α × β) where
  zero := (u.zero,v.zero)
  one := (u.one,v.one)
  step p q j := (u.step p.1 q.1 j,v.step p.2 q.2 j)

def pair (a : Grid) (u : Ops α) (v : Ops β) (f : Nat → α) (g : Nat → β) :=
  root a (both u v) (fun r => (f r,g r))

theorem pair_eq (a : Grid) (u : Ops α) (v : Ops β) (f : Nat → α) (g : Nat → β) :
    pair a u v f g = (root a u f,root a v g) := by
  have fst : Preserves (fun x y => x.1 = y) (both u v) u :=
    ⟨rfl,rfl,by rintro x _ y _ rfl rfl j; rfl⟩
  have snd : Preserves (fun x y => x.2 = y) (both u v) v :=
    ⟨rfl,rfl,by rintro x _ y _ rfl rfl j; rfl⟩
  apply Prod.ext
  · exact root_rel (a:=a) (f:=fun r => (f r,g r)) (g:=f) fst (by intros; rfl)
  · exact root_rel (a:=a) (f:=fun r => (f r,g r)) (g:=g) snd (by intros; rfl)

structure Check where
  bits : Nat
  stride : Nat
  layer : Nat
  weights : List Nat
  degrees : List Nat

namespace Check
def op (c : Check) :=
  scale c.bits (c.stride*c.bits) ((1 <<< ((c.layer+1)*c.stride*c.bits))-1) c.weights

def test (c : Check) (n data z : Nat) :=
  (List.range (n+1)).all fun s => c.degrees.all fun d =>
    decide ((z >>> (c.bits*(s+c.stride*d))) % (1 <<< c.bits) ≤
      cell data s d <<< (if d=1 then 48 else 0))

def accepted (c : Check) (a : Grid) (n data : Nat) :=
  extract a c.bits c.stride c.layer c.weights n data c.degrees = true

def withLabels (c : Check) (a : Grid) (n data count : Nat) :=
  let z := pair a (tagged a) c.op (fun r => (some (r,a.high r),0)) (fun _ => 0)
  (z.1 == (some (0,0),count)) && c.test n data z.2

def together (c d : Check) (a : Grid) (n data : Nat) :=
  let z := pair a c.op d.op (fun _ => 0) (fun _ => 0)
  c.test n data z.1 && d.test n data z.2

theorem withLabels_ok {c : Check} {a : Grid} {n data count : Nat}
    (h : c.withLabels a n data count = true) :
    replay a = (some (0,0),count) ∧ c.accepted a n data := by
  simp only [withLabels,pair_eq,Bool.and_eq_true,beq_iff_eq] at h
  exact h

theorem together_ok {c d : Check} {a : Grid} {n data : Nat}
    (h : c.together d a n data = true) : c.accepted a n data ∧ d.accepted a n data := by
  simp only [together,pair_eq,Bool.and_eq_true] at h
  exact h

#print axioms withLabels_ok
#print axioms together_ok
end Check
end Uniform2754.Packet.Sweep
