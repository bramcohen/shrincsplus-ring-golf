import Uniform2754HighSourceOrderedEventOrdWinCoefficients
import Uniform2754HighSourceOrderedEventOrdWinMask
import Uniform2754HighSourceOrderedEventOrdBinomialKernel

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {α : Type} [Fintype α] (k : Fin 3) (a : ℕ) (p : Phase) (S : Res)
  (m n : ℕ)

def winPay (w v : Days → ℚ) (F : ℕ → ℚ) : ℚ :=
  let t := convEntry (winWeight k a p S w true m) (winWeight k a p S v false n)
  let total := winFactor k a p S w true 1 ^ m * winFactor k a p S v false 1 ^ n
  (∑ j ∈ range 17, t j * F j) + (total - ∑ j ∈ range 17, t j) * F 16

variable (c b : RankRow α) (hc : ∀ u, (c.choice u).companion = true)
  (hb : ∀ u, (b.choice u).companion = false)

include hc hb

theorem win_pay (F : ℕ → ℚ) :
    kernelPay k a p S c b m n F = winPay k a p S m n (lossTable c) (lossTable b) F := by
  dsimp only [kernelPay,winPay,winFactor]
  rw [win_weight k a p S c true hc,win_weight k a p S b false hb,
    win_factor k a p S 1 c true hc,win_factor k a p S 1 b false hb]

theorem win_table (paid : Res) (fee : Fin 4 → ℚ) (tail : ℕ → ℚ) (g : ℕ) :
    meanTable k a p paid fee tail g (List.replicate m c ++ List.replicate n b) =
      ∑ T : Res, winPay k a p (forcedMask p T) m n (lossTable c) (lossTable b)
        (fun j => tail (min 16 (g+j))) * multiplier p paid fee T := by
  rw [kernel_table]
  apply sum_congr rfl
  intro T _
  rw [win_pay k a p T m n c b hc hb]
  exact force_weight p paid fee T (fun U =>
    winPay k a p U m n (lossTable c) (lossTable b) (fun j => tail (min 16 (g+j))))

#print axioms win_table
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
