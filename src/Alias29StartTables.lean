import Alias29DpRows
import Alias29StartMarks
namespace Alias29.Images.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 4300
set_option maxHeartbeats 130000

def blank (s : MachineState) := ∀ a : Word, 65536 ≤ a.toNat → a.toNat < 262144 → s.getMem a = 0
def tables (s : MachineState) := Dp.DpInMem s 65536 43 396 ∧ Dp.DpInMem s 163840 54 435

theorem preservation {a b : Nat} {s t : MachineState} (h : Dp.MemEqOutside [(a,b)] s t)
    (x : Word) (hx : x.toNat < a ∨ b ≤ x.toNat) : t.getMem x = s.getMem x := by
  refine h x ?_
  intro y hy
  rw [List.mem_singleton] at hy
  subst y
  exact hx

theorem tables_run {s : MachineState} (h : dpCall s 4272 65536 43 396) (hz : blank s) :
    ∃ t k cyc, k ≤ 42005 ∧ cyc ≤ 42005 ∧ Steps Sign.image s k cyc t ∧
      t.pc = 4292#64 ∧ t.getReg .x2 = s.getReg .x2 ∧ tables t ∧
      ∀ a : Word, a.toNat < 65536 ∨ 262144 ≤ a.toNat → t.getMem a = s.getMem a := by
  obtain ⟨hp,r,h0,h1,h2,h3⟩ := h
  obtain ⟨u,k,c,hk,hc,st,⟨pu,ru,mu⟩,tab⟩ :=
    Dp.build_run Sections.sign_CODE_build_dp0_only_at s hp 1 (by decide)
      (fun a ha hb => hz a ha (lt_of_lt_of_le hb (by decide))) h0 h1 h2 h3
  rw [r] at pu
  have step := run44 u (pu.trans (by decide)) True.intro
  have m : ∀ x : Word, x.toNat < 65536 ∨ 163840 ≤ x.toNat → u.getMem x = s.getMem x :=
    preservation mu
  have hz' : ∀ a : Word, 163840 ≤ a.toNat → a.toNat < 262144 → (st44 u).getMem a = 0 := by
    intro a ha hb
    exact (m a (.inr ha)).trans (hz a (by omega) hb)
  obtain ⟨t,k',c',hk',hc',st',⟨pt,rt,mt⟩,tab'⟩ :=
    Dp.build_run Sections.sign_CODE_build_dp0_only_at (st44 u) rfl 0 (by decide)
      hz' rfl rfl rfl rfl
  have m' : ∀ x : Word, x.toNat < 163840 ∨ 262144 ≤ x.toNat → t.getMem x = u.getMem x :=
    preservation mt
  refine ⟨_,_,_,by omega,by omega,(st.trans step).trans st',pt.trans (by change 4292#64 &&& ~~~1#64 = _; decide),
    (rt _ (by decide)).trans (ru .x2 (by decide)),⟨?_,tab'⟩,?_⟩
  · intro i hi j hj
    have h : (BitVec.ofNat 64 (65536 + 8192*i + 512 + 8*j)).toNat < 163840 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
    exact (m' _ (.inl h)).trans (tab i hi j hj)
  · intro a ha
    exact (m' a (by omega)).trans (m a (by omega))

#print axioms tables_run
end Alias29.Images.Startup
