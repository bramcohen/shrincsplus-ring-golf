import Alias29StartTables
namespace Alias29.Images.Startup
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
set_option maxRecDepth 3900
set_option maxHeartbeats 130000

def fresh (x y : Node) : Hot.Filter := ⟨mark y,mark x,fun _ => false,fun _ _ => false⟩
def clear (s : MachineState) := ∀ a : Word, 393216 ≤ a.toNat → a.toNat < 423680 → s.getMem a = 0
theorem clear.zero {s : MachineState} (h : clear s) (b x : Nat) (hb : 393216 ≤ b) (hb' : b ≤ 397312)
    (hx : x < 210944) : (Hot.forbidden s (BitVec.ofNat 64 b) (BitVec.ofNat 64 x) != 0) = false := by
  have e := Retry.address b x hb' hx
  have z := h _ (by rw [e];omega) (by rw [e];omega)
  unfold Hot.forbidden
  unfold Retry.addr at z
  rw [z]
  simp
theorem prep {s : MachineState} {x y : Node} (h : clear s) (d : At s 16736256 signData)
    (m : marked s x y) : Prepared s (fresh x y) :=
  ⟨d,m.1,m.2.1,fun r => (h.zero 393216 r.val (by decide) (by decide) (by omega)).symm,
    fun r y => (h.zero 397312 (512*r.val+y.val) (by decide) (by decide) (by omega)).symm⟩

def same (s t : MachineState) := ∀ a : Word, (a.toNat < 4992 ∨ 5040 ≤ a.toNat) →
  (a.toNat < 65536 ∨ 262144 ≤ a.toNat) → t.getMem a = s.getMem a
structure Loaded (s t : MachineState) (x y : Node) : Prop where
  pc : t.pc = 4292#64
  sp : t.getReg .x2 = s.getReg .x2
  frame : same s t
  words : marked t x y
  dp : tables t
  selected : Prepared t (fresh x y)

theorem setup {s : MachineState} {x y : Node} (hp : s.pc = 4140#64) (d : At s 16736256 signData)
    (hz : blank s) (cl : clear s) (h : pairAt s x y) :
    ∃ t k cyc, k ≤ 43348 ∧ cyc ≤ 43372 ∧ Steps Sign.image s k cyc t ∧ Loaded s t x y := by
  obtain ⟨u,k,c,hk,hc,st,pu,r,m,f⟩ := twoMarks hp d h
  have b : blank u := fun a ha hb => (f a (by omega)).trans (hz a ha hb)
  obtain ⟨t,k',c',hk',hc',st',pt,r',tab,g⟩ := tables_run pu b
  have e : same s t := fun a ha hb => (g a hb).trans (f a ha)
  have high : Caller.High s t 262144 := fun a ha => e a (by omega) (.inr ha)
  have keys : marked t x y := by
    unfold marked
    rw [g _ (by decide),g _ (by decide),g _ (by decide),g _ (by decide),g _ (by decide),g _ (by decide)]
    exact m
  have hm : clear t := fun a ha hb => (high a (by omega)).trans (cl a ha hb)
  exact ⟨_,_,_,by omega,by omega,st.trans st',pt,r'.trans r,e,keys,tab,
    prep hm (high.keep d (by decide) (by rw [signLength];decide)) keys⟩

theorem same.salt_eq {s t : MachineState} (e : same s t) : salt t = salt s := by
  unfold salt
  rw [e _ (by decide) (by decide),e _ (by decide) (by decide),e _ (by decide) (by decide),
      e _ (by decide) (by decide),e _ (by decide) (by decide),e _ (by decide) (by decide)]
theorem same.stream_eq {s t : MachineState} (e : same s t) (a : BitVec 256) : stream t a = stream s a := by
  unfold stream
  rw [e _ (by decide) (by decide),e _ (by decide) (by decide),
      e _ (by decide) (by decide),e _ (by decide) (by decide)]
#print axioms setup
end Alias29.Images.Startup
