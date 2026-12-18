import Alias29RetryWrites
namespace Alias29.Images.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot
set_option maxHeartbeats 85000

def Legal (b x : Nat) :=
  b = 393216 ∧ x < 412 ∨ b = 397312 ∧ x < 210944

theorem Legal.range {b x : Nat} (h : Legal b x) : b ≤ 397312 ∧ x < 210944 := by
  unfold Legal at h;omega
theorem canonical {b x d y : Nat} (h : Legal b x) (g : Legal d y) :
    (addr (BitVec.ofNat 64 d) (BitVec.ofNat 64 y) = addr (BitVec.ofNat 64 b) (BitVec.ofNat 64 x) ∧
      (BitVec.ofNat 64 x).toNat%64 = (BitVec.ofNat 64 y).toNat%64) ↔ b=d ∧ x=y := by
  obtain ⟨hb,hx⟩ := h.range
  obtain ⟨hd,hy⟩ := g.range
  rw [←BitVec.toNat_inj,address d y hd hy,address b x hb hx,BitVec.toNat_ofNat,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show x<2^64 by omega),Nat.mod_eq_of_lt (show y<2^64 by omega)]
  unfold Legal at *
  omega

theorem bitNat (s t : MachineState) (b x d y : Nat) (l : Legal b x) (g : Legal d y)
    (h : t.mem = set s.mem (BitVec.ofNat 64 b) (BitVec.ofNat 64 x)) :
    (forbidden t (BitVec.ofNat 64 d) (BitVec.ofNat 64 y) != 0) =
      ((forbidden s (BitVec.ofNat 64 d) (BitVec.ofNat 64 y) != 0) || decide (b=d ∧ x=y)) := by
  rw [bit _ _ _ _ _ _ h]
  simp only [canonical l g]

def disable (f : Hot.Filter) (i : Fin 412) : Hot.Filter :=
  {f with disabled := fun j => f.disabled j || decide (i = j)}
def fill (f : Hot.Filter) (i : Fin 412) (x : Fin 512) : Hot.Filter :=
  {f with filled := fun j y => f.filled j y || decide (i=j ∧ x=y)}

theorem changed {s t : MachineState} {f : Hot.Filter} (m : Matches s f)
    (a : t.getReg .x23 = s.getReg .x23) (b : t.getReg .x22 = s.getReg .x22)
    (i : Fin 412) (h : t.mem = set s.mem 393216 (BitVec.ofNat 64 i.val)) :
    Matches t (disable f i) := by
  obtain ⟨l,r,u,v⟩ := m
  refine ⟨a.trans l,b.trans r,?_,?_⟩
  · intro j
    have e := bitNat s t 393216 i.val 393216 j.val (Or.inl ⟨rfl,i.isLt⟩) (Or.inl ⟨rfl,j.isLt⟩) h
    change (f.disabled j || decide (i=j)) = _
    rw [u]
    simp only [true_and,← Fin.ext_iff] at e
    exact e.symm
  · intro j y
    have e := bitNat s t 393216 i.val 397312 (512*j.val+y.val) (Or.inl ⟨rfl,i.isLt⟩)
      (Or.inr ⟨rfl,by omega⟩) h
    simp only [show (393216:Nat) ≠ 397312 by decide,false_and,decide_false,Bool.or_false] at e
    exact (v j y).trans e.symm

theorem inserted {s t : MachineState} {f : Hot.Filter} (m : Matches s f)
    (a : t.getReg .x23 = s.getReg .x23) (b : t.getReg .x22 = s.getReg .x22)
    (i : Fin 412) (x : Fin 512) (h : t.mem = set s.mem 397312 (BitVec.ofNat 64 (512*i.val+x.val))) :
    Matches t (fill f i x) := by
  obtain ⟨l,r,u,v⟩ := m
  refine ⟨a.trans l,b.trans r,?_,?_⟩
  · intro j
    have e := bitNat s t 397312 (512*i.val+x.val) 393216 j.val (Or.inr ⟨rfl,by omega⟩)
      (Or.inl ⟨rfl,j.isLt⟩) h
    simp only [show (397312:Nat) ≠ 393216 by decide,false_and,decide_false,Bool.or_false] at e
    exact (u j).trans e.symm
  · intro j y
    have e := bitNat s t 397312 (512*i.val+x.val) 397312 (512*j.val+y.val) (Or.inr ⟨rfl,by omega⟩)
      (Or.inr ⟨rfl,by omega⟩) h
    change (f.filled j y || decide (i=j ∧ x=y)) = _
    rw [v]
    have eq : 512*i.val+x.val = 512*j.val+y.val ↔ i=j ∧ x=y := by omega
    simp only [true_and,eq] at e
    exact e.symm
#print axioms changed
#print axioms inserted
end Alias29.Images.Retry
