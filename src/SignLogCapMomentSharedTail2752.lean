import SignLogCapLowerSupply2752
import SignLogCapMomentSkipTables2752
import SignLogCapMomentShared2752

/-! LiveReplayTables2752. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (image sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Finset BigOperators
noncomputable section
set_option autoImplicit false
open Classical

set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
namespace FreshCut
variable {D : Finset Query} (sk : SecretKey) {α : Type} (top : OracleComp HashSpec α) (m : Message)
  (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
  (mark0 : Message → (D → Option (BitVec 256)) → Mark)


variable {i : ℕ} {g g' : D → BitVec 256}

open Uniform2752.Digest (acceptance)
open Uniform2752.SignSheet15 (rate15 blockRate_lt_rate15)
open Uniform2752.PhysSheet (mStrat)

def TailEstimates (i : ℕ) (j : Level) (c : K D) (s : Fin 3) (Y : ℝ) : Prop :=
  ∃ (Next : ℕ → Ctx D → MachineState → Prop) (N : ℕ) (v Yout : ℝ) (A f : ℕ → ℝ),
    0 ≤ v ∧ 0 ≤ Yout ∧ (∀ n, 0 ≤ A n) ∧ (∀ n, 0 ≤ f n) ∧
    Chain.back N A f v Yout 0 ≤ Y ∧
    let top := Top.root Top.scanFull sk
    let tree := keyedView tree0 top
    let mark := keyedView mark0 top
    let t := onTables sk tree0 mark0 m
    let strat := fun g => stratAt sub sk tree mark i (m, g)
    let r0 := fun g => kap sk top m tree0 mark0 i g = c ∧ t.live i g = some j ∧ t.kind i g = .shared ∧ strat g = s
    let V := fun g => (t.live (i + 1) g).elim 1 sheet15Flow.value
    let R := blockRate BUDGET_SIGN
    let run := runC sk top m i r0
    let e0 := e0C sk top m i tree0 mark0 s
    let stop := StopC sk m i tree0 mark0 j Next
    let e := Chain.stageEnd run e0 stop
    let obs := Chain.stageObs run (obsC sk top m i r0) e0 stop
    let pass := fun n g => PassC sk m i tree0 mark0 j Next n (e (n+1) g) (run g (e (n+1) g))
    let fail := fun n g => FailC sk m i tree0 mark0 j n (e (n+1) g) (run g (e (n+1) g))
    let reach := fun n g => r0 g ∧ ∀ k, k < n → pass k g
    let factor := fun n g => R ^ ((run g (e (n+1) g)).1.compressions - (run g (e n g)).1.compressions)
    (∀ n, n < N → ∀ g, reach n g → fail n g → V g ≤ v) ∧
    (∀ n, n < N → ∀ z,
        (𝔼 g, if obs n g = z ∧ reach n g ∧ pass n g then factor n g else 0) ≤
          A n * 𝔼 g, if obs n g = z ∧ reach n g then (1 : ℝ) else 0) ∧
    (∀ n, n < N → ∀ z,
        (𝔼 g, if obs n g = z ∧ reach n g ∧ fail n g then factor n g else 0) ≤
          f n * 𝔼 g, if obs n g = z ∧ reach n g then (1 : ℝ) else 0) ∧
    (∀ g, reach N g →
        R ^ (t.fee (i+1) g - (run g (e N g)).1.compressions) * V g ≤ Yout)

theorem shared_tail_price (i : ℕ) (hi : i < 2^25) (j : Level) (c : K D)
    (s : Fin 3) (Y : ℝ) (q : ℕ → Level → K D → D)
    (valid : OnLive sk (Top.root Top.scanFull sk) m tree0 mark0 q)
    (est : TailEstimates sk m tree0 mark0 i j c s Y) :
    let top := Top.root Top.scanFull sk
    let tree := keyedView tree0 top
    let mark := keyedView mark0 top
    let t := onTables sk tree0 mark0 m
    let strat := fun g => stratAt sub sk tree mark i (m, g)

    let τ := kap sk top m tree0 mark0 i
    (𝔼 g, if τ g = c then
       (if t.live i g = some j ∧ t.kind i g = .shared ∧ strat g = s
        then quote sheet15Flow t (i+1) g else 0) else 0) ≤
      (blockRate BUDGET_SIGN ^ b0C sk top m tree0 mark0 i c *
        (rate15 : ℝ) * sharedPrefixPrice s * Y) *
        (𝔼 g, if τ g = c ∧ ∃ w,
          Uniform2752.PhysSelect.kind (markC sk top m tree0 mark0 i c)
            (fsC sk top m tree0 mark0 i c) (g (q i j c)) = .shared s.val w
          then (1 : ℝ) else 0) := by
  intro top tree mark t strat τ
  obtain ⟨Next,N,v,Yout,A,f,hv,hY,hA,hf,back,tail⟩ := est
  obtain ⟨failV,pass,fail,final⟩ := tail
  exact hshared_s_prefix_price sk top m tree0 mark0 t.inner sheet15Flow
    (fun k _ => kap sk top m tree0 mark0 k) q
    (fun k _ => b0C sk top m tree0 mark0 k)
    (fun k _ => markC sk top m tree0 mark0 k)
    (fun k _ => fsC sk top m tree0 mark0 k)
    i hi j c s Next N (rate15 : ℝ) v Yout Y A f
    (le_of_lt blockRate_lt_rate15)
    (fun k => zero_le_one.trans (sheet15Flow_value_ge_one k))
    hv hY hA hf back
    (fun x => SignerLog.Scan.Offers.lower_supply (entryOf sub sk x) (tree x) (hashOf x) (mark x))
    (fun k l => cut_hmark k l) (fun k l => cut_hfs k l) valid (fun k l => cut_hb k l)
    failV pass fail final

#print axioms shared_tail_price

end FreshCut
end
end Alias29.U2752.LogCap.Price
