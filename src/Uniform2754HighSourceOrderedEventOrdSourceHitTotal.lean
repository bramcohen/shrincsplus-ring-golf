import Uniform2754HighSourceOrderedEventOrdSourcePhysical
import Uniform2754HighSourceOrderedEventOrdSourceHitAverage

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
open Contacts Batch Finset OrderedChain
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000


namespace Packed.Markers.Source
open Reentry.Ordinary2754.Triple

def hitTotal (u : Fin 3) (f : FrameOf) (t a g v x : ℕ) (q : ℚ) (s : Ticket) :=
  ∑ i ∈ range (lengthAt a g),
    let d := first a g+i
    let k := level a g+i
    hitWeight (residue (sibling v*2^d+1024) (x*2^k)) (2^d+1)
      (pathCode u f (t+a) k s) q d

theorem total_average (u : Fin 3) (f : FrameOf) {t a g : ℕ} (ht : t+a+10 ≤ 46)
    (ha : a ≤ 6) (hg : g < a+10) (v x : ℕ) {q : ℚ} (hq : 0 ≤ q)
    (H : Ticket → Prop)
    (hs : ∀ k ≤ 10, ∀ s, H s → ∀ b : Bits k, H (Wide.replace s (t+a) b)) :
    VisitBound.weight H (hitTotal u f t a g v x q) ≤
      probability H * siblingCost a g v x q := by
  unfold hitTotal siblingCost
  simp only [mul_sum]
  apply le_trans _ (sum_le_sum (s := range (lengthAt a g)) (fun i hi =>
    have hk : level a g+i ≤ 10 := by
      have he := (depths ha hg).2
      rw [mem_range] at hi
      omega
    hit_average u f (a := t+a) (k := level a g+i) (by omega)
      H (hs _ hk) (Nat.mod_lt _ (by decide : 0 < 2049)) hk (first a g+i) hq))
  unfold VisitBound.weight avg
  rw [←sum_div]
  conv_rhs => rw [sum_comm]
  apply le_of_eq
  apply congrArg (fun z : ℚ => z / (Fintype.card Ticket : ℚ))
  apply sum_congr rfl
  intro s _
  by_cases h : H s <;> simp [h,residue]

#print axioms total_average
end Packed.Markers.Source
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.VisitBound
