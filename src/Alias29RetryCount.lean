import Alias29RetryReport
namespace Alias29.Images.Retry
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Hot
open ShrincsGolfCandidate.M167_2832.Machine.Rv
set_option maxHeartbeats 75000
set_option maxRecDepth 2800
def Count (s : MachineState) (n k : Nat) :=
  (s.getReg .x18).toNat + n = (s.getReg .x19).toNat ∧ (s.getReg .x20).toNat + k = 26
def Advance (s t : MachineState) (n k : Nat) :=
  0 < n ∧ 0 < k ∧ t.pc = initPC ∧ t.mem = s.mem ∧
    t.getReg .x2 = s.getReg .x2 ∧ t.getReg .x8 = s.getReg .x8 ∧ t.getReg .x9 = s.getReg .x9 ∧
    t.getReg .x19 = s.getReg .x19 ∧ t.getReg .x21 = s.getReg .x21 ∧
    t.getReg .x22 = s.getReg .x22 ∧ t.getReg .x23 = s.getReg .x23 ∧
    (t.getReg .x18).toNat = (s.getReg .x18).toNat + 1 ∧
    (t.getReg .x20).toNat = (s.getReg .x20).toNat + 1 ∧ Count t n k

theorem count (s : MachineState) (n k : Nat) (hp : s.pc = 5180#64) (hc : Count s (n+1) (k+1)) :
    ∃ j t, Steps Sign.image s j j t ∧ j ≤ 8 ∧
      (Advance s t n k ∨ ((n = 0 ∨ k = 0) ∧ Caller.Reject Sign.image s t)) := by
  obtain ⟨hn,hk⟩ := hc
  have h19 := (s.getReg .x19).isLt
  have a : (s.getReg .x18+1).toNat = (s.getReg .x18).toNat+1 := by
    rw [BitVec.toNat_add,show (1 : Word).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  have b : (s.getReg .x20+1).toNat = (s.getReg .x20).toNat+1 := by
    rw [BitVec.toNat_add,show (1 : Word).toNat = 1 from rfl,Nat.mod_eq_of_lt (by omega)]
  have g := run271 s hp True.intro
  have p : (st271 s).pc = if BitVec.ult 25 (s.getReg .x20+1) then 5204#64 else 5192#64 := rfl
  simp only [BitVec.ult,decide_eq_true_eq,b,show (25 : Word).toNat = 25 from rfl] at p
  by_cases e : k = 0
  · rw [if_pos (by omega)] at p
    have h := run277 _ p True.intro
    exact ⟨_,_,g.trans h,by decide,Or.inr ⟨Or.inr e,call277 _,rfl,rfl,rfl⟩⟩
  rw [if_neg (by omega)] at p
  have g' := g.trans (run274 _ p True.intro)
  have p' : (st274 (st271 s)).pc =
      if BitVec.ult (s.getReg .x18+1) (s.getReg .x19) then initPC else 5200#64 := rfl
  simp only [BitVec.ult,decide_eq_true_eq,a] at p'
  by_cases z : n = 0
  · rw [if_neg (by omega)] at p'
    have g'' := g'.trans (run276 _ p' True.intro)
    have h := run277 (st276 (st274 (st271 s))) rfl True.intro
    exact ⟨_,_,g''.trans h,by decide,Or.inr ⟨Or.inl z,call277 _,rfl,rfl,rfl⟩⟩
  rw [if_pos (by omega)] at p'
  refine ⟨_,_,g',by decide,Or.inl ⟨by omega,by omega,p',rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,a,b,?_,?_⟩⟩
  · change (s.getReg .x18+1).toNat+n = (s.getReg .x19).toNat
    omega
  · change (s.getReg .x20+1).toNat+k = 26
    omega
#print axioms count
end Alias29.Images.Retry
