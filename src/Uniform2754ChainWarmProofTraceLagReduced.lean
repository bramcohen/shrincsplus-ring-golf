import Uniform2754ChainWarmProofTraceLagReach
import Uniform2754ChainWarmProofTraceBasis
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)
open PhysicalSum.ChainRim.Temperature (jointValid Current)

set_option maxHeartbeats 2000000
set_option maxRecDepth 26000
set_option exponentiation.threshold 65536
open Wide.History2754.Draws

namespace Forward.RoundedRates.Send
namespace Sleep
open Send.Shared
abbrev LagKey := ℕ × ℕ × ℕ × ℕ
def lags (q : ℕ) := range (q+1) ×ˢ range (q+1) ×ˢ range (q+1) ×ˢ range (q+1)
def support (q : ℕ) (d : Fin 4) (x : Shared.Label) (s p : ℕ) (k : LagKey) : Shared.Eval :=
  fun e m v => if signature q d e m v = x ∧ s ≤ e.count-e.follow ∧
    p ≤ q-(e.count+e.arrivals) ∧ (e.follow,e.arrivals,e.late) = k.2 ∧ k.1 ≤ e.recent
    then constant e s p * (ages e q p (e.recent-k.1) : ℚ) else 0

def entry (q : ℕ) (B : WarmCore.Cube) (x : Shared.Label) (j : Shared.Index) (k : LagKey) :=
  lagMat (q-(x.1+k.2.2.1)) (x.1-k.2.1) k.2.1 k.2.2.1 k.2.2.2 (Send.endPrice B)
    x.2.2.2 j.1 j.2.1 j.2.2 k.1

theorem splitLag (q : ℕ) (d : Fin 4) (B : WarmCore.Cube) (x : Shared.Label) (j : Shared.Index)
    (e : Ticket) (m v : Mask) (he : Fits q e) :
    payment q d B x j e m v =
      Shared.mix (lags q) (entry q B x j) (support q d x j.1 j.2.1) e m v := by
  unfold payment Shared.mix
  split
  next h =>
    obtain ⟨rfl,hs,hp⟩ := h
    rw [lagRowEq he _ _ _ _ _ hs]
    let key := fun i : ℕ => (e.recent-i,e.follow,e.arrivals,e.late)
    have sub : (range (e.recent+1)).image key ⊆ lags q := by
      intro k hk
      obtain ⟨a,_,rfl⟩ := mem_image.mp hk
      simp only [lags,key,mem_product,mem_range]
      obtain ⟨_,_,_,_,_⟩ := he
      omega
    rw [←sum_subset sub]
    · rw [sum_image]
      · unfold lagRow
        rw [mul_sum]
        apply sum_congr rfl
        intro i hi
        rw [mem_range] at hi
        simp only [support,key,entry,signature,hs,hp,Nat.sub_le,
          and_self,if_true,show e.recent-(e.recent-i)=i by omega]
        ring
      intro a ha b hb hab
      simp only [key,Prod.mk.injEq,mem_coe,mem_range] at ha hb hab
      omega
    intro k _ hn
    unfold support
    split
    next h =>
      exfalso
      apply hn
      refine mem_image.mpr ⟨e.recent-k.1,mem_range.mpr (by omega),?_⟩
      exact Prod.ext (show e.recent-(e.recent-k.1)=k.1 by omega) h.2.2.2.1
    rw [mul_zero]
  next h =>
    symm
    apply sum_eq_zero
    intro k _
    unfold support
    split
    next a => exact False.elim (h ⟨a.1,a.2.1,a.2.2.1⟩)
    rw [mul_zero]

#print axioms splitLag
end Sleep
end Forward.RoundedRates.Send
namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
theorem evalAgree {i : Fin 28} (T : Frames i) (d : Fin 4)
    (f g : Send.Shared.Eval)
    (h : ∀ e m v, Send.Sleep.Fits (i.val+1) e → f e m v = g e m v) :
    evaluate T d f = evaluate T d g := by
  unfold evaluate
  apply sum_congr rfl
  intro s hs
  exact congrArg (fun a : ℚ => keptMass T s * a)
    (Send.Sleep.agree (i.val+1) 26 d (Send.midPrice Bulk.Capped.grid.m) s
      ((memUniverse s _).mp (mem_filter.mp hs).1) f g h)

theorem sharedLag {i : Fin 28} (T : Frames i) (d : Fin 4) (B : WarmCore.Cube)
    (x : Send.Shared.Label) (j : Send.Shared.Index) :
    evaluate T d (Send.Shared.payment (i.val+1) d B x j) =
      ∑ k ∈ lags (i.val+1), Send.Sleep.entry (i.val+1) B x j k *
        evaluate T d (Send.Sleep.support (i.val+1) d x j.1 j.2.1 k) := by
  exact (evalAgree T d _ _ (splitLag (i.val+1) d B x j)).trans
    (evaluateMix T d (lags (i.val+1)) (Send.Sleep.entry (i.val+1) B x j)
      (Send.Sleep.support (i.val+1) d x j.1 j.2.1))

#print axioms sharedLag
end Forward.RoundedRates.Direct.Inverse.Frames
namespace Forward.RoundedRates.Send
namespace Sleep
open Send.Shared

def adjust (x : Shared.Label) (s : ℕ) (k : LagKey) : ℚ :=
  ((x.1-k.2.1).descFactorial s : ℚ)

theorem scaled (q : ℕ) (d : Fin 4) (x : Shared.Label) (s p : ℕ) (k : LagKey) :
    support q d x s p k =
      Shared.mix ({()} : Finset Unit) (fun _ => adjust x s k) (fun _ => support q d x 0 p k) := by
  funext e m v
  simp only [Shared.mix,sum_singleton,support,Nat.zero_le,true_and]
  by_cases h : signature q d e m v = x ∧ p ≤ q-(e.count+e.arrivals) ∧
      (e.follow,e.arrivals,e.late) = k.2 ∧ k.1 ≤ e.recent
  · rw [if_pos h]
    have hc : x.1 = e.count := (congrArg Prod.fst h.1).symm
    have hf : k.2.1 = e.follow := (congrArg Prod.fst h.2.2.1).symm
    unfold adjust
    rw [hc,hf]
    by_cases hs : s ≤ e.count-e.follow
    · rw [if_pos ⟨h.1,hs,h.2⟩]
      simp only [constant,Nat.descFactorial_zero,Nat.cast_mul,Nat.cast_one]
      ring
    rw [if_neg (fun u => hs u.2.1),Nat.descFactorial_eq_zero_iff_lt.mpr (by omega),Nat.cast_zero,zero_mul]
  rw [if_neg h,if_neg (fun u => h ⟨u.1,u.2.2⟩),mul_zero]

end Sleep
end Forward.RoundedRates.Send
namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
theorem sharedAge {i : Fin 28} (T : Frames i) (d : Fin 4) (B : WarmCore.Cube)
    (x : Send.Shared.Label) (j : Send.Shared.Index) :
    evaluate T d (Send.Shared.payment (i.val+1) d B x j) =
      ∑ k ∈ lags (i.val+1), (Send.Sleep.entry (i.val+1) B x j k * Send.Sleep.adjust x j.1 k) *
        evaluate T d (Send.Sleep.support (i.val+1) d x 0 j.2.1 k) := by
  rw [sharedLag]
  apply sum_congr rfl
  intro k _
  rw [Send.Sleep.scaled,evaluateMix,sum_singleton,mul_assoc]

#print axioms sharedAge
end Forward.RoundedRates.Direct.Inverse.Frames
namespace Forward.RoundedRates.Send
namespace Sleep
open Send.Shared

def lagMatch (q : ℕ) (d : Fin 4) (x : Shared.Label) (p : ℕ) (k : LagKey) (e : Ticket) :=
  if e.count = x.1 ∧ (e.cell q d 0).limit = x.2.1 ∧ p ≤ q-(e.count+e.arrivals) ∧
      (e.follow,e.arrivals,e.late) = k.2 ∧ k.1 ≤ e.recent
    then constant e 0 p * (ages e q p (e.recent-k.1) : ℚ) else 0

theorem lagMatchEq (q : ℕ) (d : Fin 4) (x : Shared.Label) (p : ℕ) (k : LagKey)
    (e : Ticket) (m v : Mask) :
    support q d x 0 p k e m v =
      if m = x.2.2.1 ∧ v = x.2.2.2 then lagMatch q d x p k e else 0 := by
  rcases x with ⟨a,b,u,w⟩
  simp only [support,signature,Prod.mk.injEq,Nat.zero_le,true_and,lagMatch]
  split_ifs <;> first | rfl | tauto

def selected (q u : ℕ) (d : Fin 4) (r : Marked) (j : ℕ)
    (x : Shared.Label) (p : ℕ) (k : LagKey) :=
  let w := r.step j 0 0 0 0
  let b := q-w.base.size
  ∑ z ∈ Send.allowed w b, (edge w b z:ℚ) *
    shift z (fun n t h c a =>
      if n < u then lagMatch q d x p k (receipt q d r j n t h c a) else 0)

theorem selectedEq (q u : ℕ) (d : Fin 4) (r : Marked) (j : ℕ)
    (x : Shared.Label) (p : ℕ) (k : LagKey) (m : Mask) :
    purchase q u d m j r (support q d x 0 p k) =
      if m = x.2.2.1 then selected q u d r j x p k else 0 := by
  unfold purchase
  dsimp only
  by_cases hm : m = x.2.2.1
  · rw [if_pos hm,sum_eq_single_of_mem x.2.2.2 (mem_univ _)]
    · simp [selected,shift,lagMatchEq,hm]
    intro v _ hv
    simp [shift,lagMatchEq,hv]
  simp [shift,lagMatchEq,hm]

def reducedTurn (q u : ℕ) (d : Fin 4) (A : PairCharges) (s : Marked)
    (x : Shared.Label) (p : ℕ) (k : LagKey) :=
  let b := q-s.base.size
  if x.2.2.1 ∈ Bands.first d then
    ∑ z ∈ Send.allowed s b, (edge s b z:ℚ) *
      shift z (fun n t h c a =>
        if n < u then
          ∑ j ∈ range (s.base.lit+n+1),
            (A 7 x.2.2.1 s.base.lit n t j false + A 7 x.2.2.1 s.base.lit n t j true) *
              selected q u d (sent s n t h c a) j x p k
        else 0)
  else 0

theorem reducedTurnEq (q u : ℕ) (d : Fin 4) (A : PairCharges) (s : Marked)
    (x : Shared.Label) (p : ℕ) (k : LagKey) :
    Send.collect q u d A s (support q d x 0 p k) =
      reducedTurn q u d A s x p k := by
  unfold Send.collect reducedTurn
  dsimp only
  split
  next h =>
    rw [sum_eq_single_of_mem x.2.2.1 h]
    · simp [shift,selectedEq]
    intro m _ hm
    simp [shift,selectedEq,hm]
  next h =>
    apply sum_eq_zero
    intro m hm
    have ne : m ≠ x.2.2.1 := by rintro rfl; contradiction
    simp [shift,selectedEq,ne]

#print axioms reducedTurnEq
end Sleep
end Forward.RoundedRates.Send
namespace Forward.RoundedRates.Send
namespace Sleep
open Send.Shared
theorem zeroOff (q u : ℕ) (d : Fin 4) (r : Marked) (j : ℕ)
    (x : Shared.Label) (p : ℕ) (k : LagKey) (h : r.base.lit ≠ x.1 ∨ j ≠ k.2.1) :
    selected q u d r j x p k = 0 := by
  unfold selected
  dsimp only
  apply sum_eq_zero
  intro z _
  simp only [shift,lagMatch]
  split
  · split
    next h' =>
      have a := h'.1
      have b := congrArg Prod.fst h'.2.2.2.1
      simp only [receipt] at a b
      exact False.elim (h.elim (fun h => h a) (fun h => h b))
    exact mul_zero _
  exact mul_zero _

def singletonTurn (q u : ℕ) (d : Fin 4) (A : PairCharges) (s : Marked)
    (x : Shared.Label) (p : ℕ) (k : LagKey) :=
  let b := q-s.base.size
  if x.2.2.1 ∈ Bands.first d ∧ k.2.1 ≤ x.1 then
    ∑ z ∈ Send.allowed s b, (edge s b z:ℚ) *
      shift z (fun n t h c a =>
        if n < u ∧ s.base.lit+n = x.1 then
            (A 7 x.2.2.1 s.base.lit n t k.2.1 false + A 7 x.2.2.1 s.base.lit n t k.2.1 true) *
              selected q u d (sent s n t h c a) k.2.1 x p k
        else 0)
  else 0

theorem singletonEq (q u : ℕ) (d : Fin 4) (A : PairCharges) (s : Marked)
    (x : Shared.Label) (p : ℕ) (k : LagKey) :
    Send.collect q u d A s (support q d x 0 p k) =
      singletonTurn q u d A s x p k := by
  rw [reducedTurnEq]
  unfold reducedTurn singletonTurn
  dsimp only
  by_cases hm : x.2.2.1 ∈ Bands.first d
  · simp only [hm,if_true,true_and,shift]
    split
    next hc =>
      apply sum_congr rfl
      intro z _
      congr 1
      split
      next hu =>
        split
        next he =>
          rw [sum_eq_single_of_mem k.2.1 (mem_range.mpr (by omega))]
          intro j _ hj
          rw [zeroOff _ _ _ _ _ _ _ _ (Or.inr hj),mul_zero]
        next he =>
          apply sum_eq_zero
          intro j _
          rw [zeroOff _ _ _ _ _ _ _ _ (Or.inl (fun h => he ⟨hu,h⟩)),mul_zero]
      next hu => rw [if_neg (fun h => hu h.1)]
    next hc =>
      apply sum_eq_zero
      intro z _
      split
      · suffices ∀ j ∈ range (s.base.lit+(z.1+z.2.1+(z.2.2.1+z.2.2.2.1)+z.2.2.2.2)+1),
            (emit s z).base.lit ≠ x.1 ∨ j ≠ k.2.1 by
          apply mul_eq_zero_of_right
          apply sum_eq_zero
          intro j hj
          exact mul_eq_zero_of_right _ (zeroOff q u d (emit s z) j x p k (this j hj))
        intro j hj
        simp only [emit,sent,mem_range] at hj ⊢
        omega
      exact mul_zero _
  simp [hm]

#print axioms singletonEq

end Sleep
end Forward.RoundedRates.Send
namespace Forward.RoundedRates.Direct.Inverse.Frames
open Send.Sleep
variable {i : Fin 28}

def foldedWeight (T : Frames i) (d : Fin 4) (count lim : ℕ) (m : Mask) (p : ℕ) (k : LagKey) :=
  ∑ s ∈ live T, keptMass T s *
    singletonTurn (i.val+1) 26 d (Send.midPrice Bulk.Capped.grid.m) s (count,lim,m,m) p k

theorem foldedWeightEq (T : Frames i) (d : Fin 4) (x : Send.Shared.Label) (p : ℕ) (k : LagKey) :
    evaluate T d (Send.Sleep.support (i.val+1) d x 0 p k) =
      foldedWeight T d x.1 x.2.1 x.2.2.1 p k := by
  unfold evaluate foldedWeight
  apply sum_congr rfl
  intro s _
  rw [singletonEq]
  rfl

theorem foldedBasis (T : Frames i) (d : Fin 4) (B : WarmCore.Cube)
    (x : Send.Shared.Label) (j : Send.Shared.Index) :
    evaluate T d (Send.Shared.payment (i.val+1) d B x j) =
      ∑ k ∈ lags (i.val+1), (Send.Sleep.entry (i.val+1) B x j k * Send.Sleep.adjust x j.1 k) *
        foldedWeight T d x.1 x.2.1 x.2.2.1 j.2.1 k := by
  rw [sharedAge]
  apply sum_congr rfl
  intro k _
  rw [foldedWeightEq]

#print axioms foldedBasis
