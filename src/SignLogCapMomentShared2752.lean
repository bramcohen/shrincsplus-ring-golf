import SignLogCapMomentPrefix2752
import SignLogCapMomentTail2752
import SignLogCapMomentClosing2752

/-! CERT.3.2.7.0. See SharedPrefixAssembly2752.md. -/
namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (sub)
open Uniform2752.Digest (Place Mark)
open Uniform2752.Loop (History)
open Finset BigOperators Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

/-- Price a shared stratum on a concrete keyed trace. The tail inputs
are per-stage inequalities, before the stage-zero and prefix reductions. -/
theorem hshared_s_prefix_price {D : Finset Query} {α T : Type}
    (sk : SecretKey) (top : OracleComp HashSpec α) (m : Message)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (inner : ℕ → Level → Fin 3 → ℝ) (p : Sheet)
    (τ : ℕ → Level → (D → BitVec 256) → T) (q₀ : ℕ → Level → T → D)
    (b₀ : ℕ → Level → T → ℕ) (markC : ℕ → Level → T → Mark)
    (fsC : ℕ → Level → T → History Place)
    (i : ℕ) (hi : i < 2^25) (j : Level) (c : T) (s : Fin 3)
    (Next : ℕ → Ctx D → MachineState → Prop)
    (N : ℕ) (u v Yout Y : ℝ) (A f : ℕ → ℝ)
    (hu : blockRate BUDGET_SIGN ≤ u) (hv0 : ∀ k, 0 ≤ p.value k)
    (hv : 0 ≤ v) (hY : 0 ≤ Yout) (hA : ∀ n, 0 ≤ A n) (hf : ∀ n, 0 ≤ f n)
    (hYb : Chain.back N A f v Yout 0 ≤ Y) :
    let tree := keyedView tree0 top
    let mark := keyedView mark0 top
    let t := msgTrace sub sk tree mark m inner
    let strat := fun g => stratAt sub sk tree mark i (m, g)
    let r0 := fun g => τ i j g = c ∧ t.live i g = some j ∧ t.kind i g = .shared ∧ strat g = s
    let V := fun g => (t.live (i + 1) g).elim 1 p.value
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
    ∀ (parts : ∀ (x : Sample D) k l row,
        CountedSupply (entryOf sub sk x) (tree x) (hashOf x) (mark x) k l row)
      (hmark : ∀ k l d g, τ k l g = d → t.live k g = some l → markC k l d = mark (m, g))
      (hfs : ∀ k l d g, τ k l g = d → t.live k g = some l →
        fsC k l d = fsAt sub sk tree mark k (m, g))
      (hq : ∀ k l d g, τ k l g = d → t.live k g = some l →
        (q₀ k l d : Query) = scanQuery sub sk k (m, g))
      (hb : ∀ k l d g, τ k l g = d → t.live k g = some l → t.fee k g = b₀ k l d)
      (hfailV : ∀ n, n < N → ∀ g, reach n g → fail n g → V g ≤ v)
      (hS : ∀ n, n < N → ∀ z,
        (𝔼 g, if obs n g = z ∧ reach n g ∧ pass n g then factor n g else 0) ≤
          A n * 𝔼 g, if obs n g = z ∧ reach n g then (1 : ℝ) else 0)
      (hF : ∀ n, n < N → ∀ z,
        (𝔼 g, if obs n g = z ∧ reach n g ∧ fail n g then factor n g else 0) ≤
          f n * 𝔼 g, if obs n g = z ∧ reach n g then (1 : ℝ) else 0)
      (hend : ∀ g, reach N g →
        R ^ (t.fee (i+1) g - (run g (e N g)).1.compressions) * V g ≤ Yout),
    (𝔼 g, if τ i j g = c then
       (if t.live i g = some j ∧ t.kind i g = .shared ∧ strat g = s
        then quote p t (i+1) g else 0) else 0) ≤
      (R ^ b₀ i j c * u * sharedPrefixPrice s * Y) *
        (𝔼 g, if τ i j g = c ∧ ∃ w,
          Uniform2752.PhysSelect.kind (markC i j c) (fsC i j c) (g (q₀ i j c)) = .shared s.val w
          then (1 : ℝ) else 0) := by
  intro tree mark t strat r0 V R run e0 stop e obs pass fail reach factor
  intro parts hmark hfs hq hb hfailV hS hF hend
  have kind := hshared_kind_concrete sk tree mark m inner parts τ q₀ b₀ markC fsC
    hmark hfs hq hb i hi j c s
  have hV : ∀ g, 0 ≤ V g := by
    intro g
    unfold V
    cases t.live (i+1) g with
    | none => exact zero_le_one
    | some k => exact hv0 k
  have chain := tail_concrete sk top m i r0 tree0 mark0 j s Next N V R v Yout A f
    (blockRate_one _) hv hY hA hf hV (fun _ h => h.2.1)
    (closing_concrete sk m i j r0)
    (fun n hn g hg hp => hfailV n hn g ⟨hg,hp⟩) hS hF
    (fun g hg hp => hend g ⟨hg,hp⟩)
  let ev := fun g : D → BitVec 256 => τ i j g = c ∧ ∃ w,
    Uniform2752.PhysSelect.kind (markC i j c) (fsC i j c) (g (q₀ i j c)) = .shared s.val w
  have widen : ∀ g, r0 g → ev g := by
    rintro g ⟨hc,hl,hk,hs⟩
    exact ⟨hc,(kind g hc hl hk hs).1⟩
  have nonneg : 0 ≤ Y := (Chain.back_nonneg hA hf hv hY 0).trans hYb
  refine hshared_s_of_prefix p t (i := i) (j := j) (τ i j) c (q₀ i j c) (b₀ i j c)
    (markC i j c) (fsC i j c) strat s (fun g => {y | obs 0 y = obs 0 g})
    (fun g => prefCost sk tree mark s i (m,g)) (fun g => tailCost sk tree mark s i (m,g))
    u Y hu nonneg hv0 ?_ ?_
  · intro g hc hl hk hs
    obtain ⟨sel, fee, cap⟩ := kind g hc hl hk hs
    change stratAt sub sk tree mark i (m,g) = s at hs
    rw [hs] at fee cap
    exact ⟨sel,fee,cap⟩
  · exact htail_concrete sk top m i r0 tree0 mark0 j s Next N V R v Yout Y A f
      hv hY hA hf ev widen hYb chain

#print axioms hshared_s_prefix_price
end
end Alias29.U2752.LogCap.Price
