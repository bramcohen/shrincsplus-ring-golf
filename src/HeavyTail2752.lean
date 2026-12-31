import HeavyBaskets2752
import Uniform2754ChainLateProofRegions

/-! FinalDate2752 (3). No load restriction or projection on the
last class at dates 36 through 39. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Finset Contacts Batch Return.OrbitBill LargePort
open _root_.Alias29.Digest (Ticket)
open OrbitLimits.Suffix.AnyCut.Forest.Physical
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

theorem final_sizes (n j : ℕ) (lo : 36 ≤ j) :
    sizes n (span j) 8 = Icc 11 n := by
  ext m
  have h : ¬ trim (span j) m := by unfold trim span; omega
  have e : classOf m = 8 ↔ 11 ≤ m := by
    rw [Fin.ext_iff]
    change min 8 (m-3) = 8 ↔ _
    omega
  simp only [sizes,mem_filter,mem_Icc,degree,if_neg h,e]
  omega

def lastPrice {n : ℕ} (k : Fin 3) (p : Fin 44) (hn : 0 < n) (x : Ticket) (m : ℕ) : ℚ :=
  (templates (span p.val) m).card *
    ∑ H ∈ regions k hn p.isLt x, (representative k hn p.isLt x H).price m

def lastTail {n : ℕ} (k : Fin 3) (p : Fin 44) (hn : 0 < n) :=
  avg (fun x => ∑ m ∈ Icc 11 n, lastPrice k p hn x m) * leafFactor n (p.val+1)

theorem physical_tail {n : ℕ} (k : Fin 3) (p : Fin 44) (hn : 0 < n) (lo : 36 ≤ p.val) :
    _root_.Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n p.val 8 ≤ Load.unitCap k * lastTail k p hn := by
  have step (x : Ticket) (m : ℕ) (_ : m ∈ sizes n (span p.val) 8) :
      probability (bySize k x p.val (span p.val) m (prior k p.val x (n:=n))) ≤
        lastPrice k p hn x m := by
    have h : ¬ trim (span p.val) m := by unfold trim span; omega
    have endAt : p.val + span p.val ≤ 46 := by unfold span; omega
    have bound := earlier (regions k hn p.isLt x) (representative k hn p.isLt x)
      m (prior k p.val x) (span_le _) endAt (regionCover k hn p.isLt x)
    simpa only [lastPrice,degree,if_neg h] using bound
  have bound := afterLeaf (k:=k) (n:=n) (j:=p.val) (A:=prior k p.val)
    (by omega) (span_le _) 8 observed (fun _ _ e => e.1.1.2) (lastPrice k p hn) step
  rw [final_sizes n _ lo] at bound
  exact bound

#print axioms final_sizes
#print axioms physical_tail
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
