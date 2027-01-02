import SignLogCapMomentUnread2752
import SignLogCapMomentKeyRead2752
import SignLogCapMomentKeyTree2752

/-! Conditional adapters for CertificateInputs2752. Keep the premise suppliers
separate from the certificate so that they can be probed independently. -/
set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

namespace Alias29.U2752.LogCap.Price
open ShrincsGolf ShrincsGolf.Riscv OracleComp RiscvZkvm.Rv64 Alias29.Contest
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open SignerLog (sub)
open Uniform2752.Digest (Mark)
open Classical

/-- CERT.3.2.7.U and K. Only live samples require the entry and step facts. -/
theorem cut_hinv_of_live_gaps {D : Finset Query} (sk : SecretKey) (m : Message)
    (tree0 : Message → (D → Option (BitVec 256)) → MachineState)
    (mark0 : Message → (D → Option (BitVec 256)) → Mark)
    (hD : ∀ (i : ℕ) (g : D → BitVec 256), scanQuery sub sk i ((m, g) : Sample D) ∈ D)
    (i : ℕ) (j : Level)
    (entry : ∀ g : D → BitVec 256,
      liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
        (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j →
      EntryGap sk (Top.root Top.scanFull sk) m tree0 mark0 g)
    (step : ∀ g : D → BitVec 256,
      liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
        (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j →
      StepGap sk (Top.root Top.scanFull sk) m tree0 mark0 g)
    (c : K D) (hex : ∃ g, kap sk (Top.root Top.scanFull sk) m tree0 mark0 i g = c ∧
      liveAt sub sk (keyedView tree0 (Top.root Top.scanFull sk))
        (keyedView mark0 (Top.root Top.scanFull sk)) i ((m, g) : Sample D) = some j)
    (g : D → BitVec 256) (a : BitVec 256) :
    let top := Top.root Top.scanFull sk
    kap sk top m tree0 mark0 i g = c ↔
      kap sk top m tree0 mark0 i (Function.update g (q0C sk top m tree0 mark0 hD i c) a) = c :=
  cut_hinv (hD := hD) (tree0 := tree0) (mark0 := mark0) (top := Top.root Top.scanFull sk)
    (sk := sk) (m := m) i j
    (fun u hl => hunread_of_gaps (entry u hl) (step u hl) hl)
    (hkey_of_tree sk (Top.root_scanFull_tree sk) m i) c hex g a

#print axioms cut_hinv_of_live_gaps
end Alias29.U2752.LogCap.Price
