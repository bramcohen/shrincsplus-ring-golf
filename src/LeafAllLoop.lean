import LeafAllChain

/-! Composition of all 22 HT3 Horner and chain runs, with the
per-chain witnesses and a common frame for subsequent leaves. -/

namespace Alias29.U2752.LeafAll
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open LeafMark
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

variable {m : Mode} {s t u : MachineState} {h : Hash} {f k d : Nat}

private theorem end_nat (hd : d < 22) (p : Word) (hp : p.toNat ≤ 16) :
    (endpointAddr d + p).toNat = 0x6000 + 24*d + p.toNat := by
  rw [BitVec.toNat_add, endpoint_nat hd, Nat.mod_eq_of_lt (by omega)]

theorem Chain.keep (q : Chain m h s u f k d t) (hd : d < 22) (p : Word)
    (hp : Outside m p) (far : p.toNat < 0x6000 + 24*d ∨ 0x6210 ≤ p.toNat) :
    u.getMem p = s.getMem p := by
  have a := endpoint_nat hd
  have b := end_nat hd 8 (by decide)
  have c := end_nat hd 16 (by decide)
  rw [show (8 : Word).toNat = 8 from rfl] at b
  rw [show (16 : Word).toNat = 16 from rfl] at c
  exact q.frame p hp (ne_of_apply_ne BitVec.toNat (by omega))
    (ne_of_apply_ne BitVec.toNat (by omega)) (ne_of_apply_ne BitVec.toNat (by omega))

/-- Consecutive chains share their actual boundary states. -/
inductive Via (m : Mode) (h : Hash) (f k : Nat) : Nat → MachineState → MachineState → Prop
  | endAt (t : MachineState) : Via m h f k 22 t t
  | next {d s u t v} (hd : d < 22) (step : Chain m h s u f k d v)
      (tail : Via m h f k (d+1) u t) : Via m h f k d s t

theorem Via.keep (path : Via m h f k d s t) (p : Word) (hp : Outside m p)
    (far : p.toNat < 0x6000 + 24*d ∨ 0x6210 ≤ p.toNat) :
    t.getMem p = s.getMem p := by
  induction path with
  | endAt => rfl
  | next hd q _ ih => exact (ih (by omega)).trans (q.keep hd p hp far)

theorem Via.frame (path : Via m h f k d s t) (p : Word) (hp : OutsideLoop m p) :
    t.getMem p = s.getMem p := by
  have far := hp.2
  exact path.keep p hp.1 (by omega)

theorem Via.regs (path : Via m h f k d s t) : RegsPreserved loopRegs s t := by
  induction path with
  | endAt => exact .refl _ _
  | next _ q _ ih => exact fun r hr => (ih r hr).trans (q.regs r hr)

/-- The endpoint surviving each later chain is the value written by
the actual chain ending at that index. -/
theorem Via.endpoint (path : Via m h f k d s t) (j : Nat) (lo : d ≤ j) (hj : j < 22) :
    ∃ a b v, Chain m h a b f k j v ∧ t.getMem (endpointAddr j) = b.getReg .x13 ∧
      t.getMem (endpointAddr j + 8) = b.getReg .x14 ∧
      t.getMem (endpointAddr j + 16) = b.getReg .x15 := by
  induction path with
  | endAt => omega
  | @next d s u t v hd q tail ih =>
    rcases Nat.eq_or_lt_of_le lo with rfl | later
    · have same (p : Word) (hp : p.toNat ≤ 16) :
          t.getMem (endpointAddr d + p) = u.getMem (endpointAddr d + p) := by
        have e := end_nat hd p hp
        apply tail.keep
        · unfold Outside
          refine ⟨by omega, fun _ => ⟨by omega, by omega⟩⟩
        · omega
      have zero := same 0 (by decide)
      rw [add_zero] at zero
      exact ⟨_,_,_,q,zero.trans q.result.lo,(same 8 (by decide)).trans q.result.mid,
        (same 16 (by decide)).trans q.result.hi⟩
    · exact ih later

def chainSteps (m : Mode) (k d n : Nat) :=
  (22 + 46*k)*n + Fold.total (instr m) d n

def chainCycles (m : Mode) (k d n : Nat) :=
  (25 + 67*k)*n + Fold.total (ordinary m) d n + Fold.total calls d n * ORACLE_QUERY_RISCV_CYCLES

private theorem walk (cur : AtChain m s f k d) (hf : f < 412) (pos : 0 < k) (bound : k ≤ 25)
    (h : Hash) (n : Nat) (stop : d+n = 22) :
    ∃ t, Runs m h s t (chainSteps m k d n) (chainCycles m k d n) (Fold.total calls d n) ∧
      Via m h f k d s t ∧ AtChain m t f k 22 := by
  induction n generalizing s d with
  | zero =>
    rw [Nat.add_zero] at stop
    subst d
    refine ⟨s, ?_, .endAt _, cur⟩
    intro fuel
    simp [chainSteps, chainCycles, Fold.total]
  | succ n ih =>
    have hd : d < 22 := by omega
    obtain ⟨u, v, step⟩ := one cur hd hf pos bound h
    obtain ⟨t, rest, path, exit⟩ := ih step.next (by omega)
    refine ⟨t, price_eq (join (join (steps step.setupRun) step.body) rest) ?_ ?_ ?_,
      .next hd step path, exit⟩
    · rw [chainSteps, chainSteps, Fold.total.eq_2, Nat.mul_succ]
      omega
    · rw [chainCycles, chainCycles, Fold.total.eq_2, Fold.total.eq_2,
        Nat.mul_succ, Nat.add_mul _ _ ORACLE_QUERY_RISCV_CYCLES]
      omega
    · rw [Fold.total, Nat.zero_add]

def instructions (m : Mode) := if m = .sign then 40260 else 35535
def residual (m : Mode) := if m = .sign then 44401 else 39676

theorem chain_prices (m : Mode) :
    Fold.total (instr m) 0 22 = instructions m ∧
    Fold.total (ordinary m) 0 22 = residual m ∧ Fold.total calls 0 22 = 923 := by
  cases m <;> decide +kernel

theorem all_chains (cur : AtChain m s f k 0) (hf : f < 412) (pos : 0 < k) (bound : k ≤ 25)
    (h : Hash) :
    ∃ t, Runs m h s t ((22+46*k)*22 + instructions m)
      ((25+67*k)*22 + residual m + 923*ORACLE_QUERY_RISCV_CYCLES) 923 ∧
      Via m h f k 0 s t ∧ AtChain m t f k 22 := by
  obtain ⟨t, run, path, exit⟩ := walk cur hf pos bound h 22 rfl
  obtain ⟨a,b,c⟩ := chain_prices m
  rw [chainSteps, chainCycles, a, b, c] at run
  exact ⟨_,run,path,exit⟩

end Alias29.U2752.LeafAll
