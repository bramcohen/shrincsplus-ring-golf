import Uniform2754ChainWarmProofTraceChain
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.Bands.Cohorts.ChainRim.Adjusted.Tight
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Reentry.Partial.Flex.Wide Wide.History2754 Wide.History2754.Witness
open Wide.History2754.Witness.Discount Paired.History2754Arrival
open scoped Classical
noncomputable section
set_option maxHeartbeats 340000
set_option maxRecDepth 14000
open Polynomial _root_.Uniform2754.ChainRimPack

open _root_.Short2755.Primary.RootGame.Alias29.Geometry

open PhysicalSum.ChainRim.PackedRow
open PhysicalSum.ChainRim.PackedRow.MenuDP
open PhysicalSum.ChainRim (guide)

open PhysicalSum.ChainRim.Temperature (Current)

namespace Forward

namespace RoundedRates

namespace Direct

namespace Inverse

open WarmCore.Token (accumulate)
open WarmCore.Intake (Occupancy)
set_option maxHeartbeats 2600000

theorem splitColumn {α : Type} (f : α → ℕ) {I : Finset α} {v : α → ℕ}
    {w : ℕ → ℕ} {n : ℕ} (bound : ∀ x ∈ I, f x < n)
    (h : ∀ t < n, ∀ J : Finset α, J ⊆ I → (∀ x ∈ J,f x=t) → ∑ x ∈ J,v x ≤ w t) :
    ∑ x ∈ I,v x ≤ accumulate w n := by
  rw [Fallback.accEq,Fallback.addEq]
  calc
    _ = ∑ t ∈ range n, ∑ x ∈ I.filter (fun x => f x = t), v x := by
      simp only [sum_filter]
      rw [sum_comm]
      exact sum_congr rfl fun x hx => by simp [bound x hx]
    _ ≤ _ := sum_le_sum fun t ht => h t (mem_range.mp ht) _ (filter_subset _ _)
      (fun x hx => (mem_filter.mp hx).2)

theorem oneColumn {α : Type} (a : α) {I : Finset α} {v : α → ℕ}
    {w : ℕ} (h : ∀ x ∈ I,x=a) (hw : ∀ x ∈ I, v x ≤ w) : ∑ x ∈ I,v x ≤ w := by
  have s : I ⊆ {a} := fun x hx => mem_singleton.mpr (h x hx)
  calc
    _ ≤ ∑ _x ∈ I,w := sum_le_sum hw
    _ ≤ ∑ _x ∈ ({a} : Finset α),w := sum_le_sum_of_subset s
    _ = _ := sum_singleton _ _

def relaxed (s : Marked) (q : ℕ) :=
  s.base.size ≤ q ∧ s.two ≤ s.base.two ∧ s.three ≤ s.base.three ∧
    s.one ≤ 1 ∧ s.two ≤ 1 ∧ s.three ≤ 1

def gross (W : Occupancy) (q k : ℕ) :=
  accumulate (fun i => accumulate (fun g => accumulate (fun c =>
    accumulate (fun F => accumulate (fun G => accumulate (fun C => W k i g c F G C)
      (min c 1+1)) (min g 1+1)) 2)
      (q-k-i-g+1)) (q-k-i+1)) (q-k+1)

theorem grossBound (q : ℕ) (W : Occupancy) (S : Machine.State) (hs : ∀ s ∈ S.retained, relaxed s q)
    (hw : ∀ s ∈ S.retained,S.fineWeight s ≤ weight W s) (k : ℕ) :
    Limit.totals S.retained S.fineWeight k ≤ gross W q k := by
  unfold Limit.totals gross
  let I := S.retained.filter (fun s => s.base.lit=k)
  have h (x) (hx : x ∈ I) : x.base.lit=k ∧ relaxed x q :=
    ⟨(mem_filter.mp hx).2,hs x (mem_filter.mp hx).1⟩
  apply splitColumn (fun s => s.base.one)
  · intro x hx
    have a := h x hx
    simp only [relaxed,Counts.size] at a
    omega
  intro i hi J j ei
  apply splitColumn (fun s => s.base.two)
  · intro x hx
    have a := h x (j hx)
    have b := ei x hx
    simp only [relaxed,Counts.size] at a
    omega
  intro g hg U u eg
  apply splitColumn (fun s => s.base.three)
  · intro x hx
    have a := h x (j (u hx))
    have b := ei x (u hx)
    have d := eg x hx
    simp only [relaxed,Counts.size] at a
    omega
  intro c hc V v ec
  apply splitColumn (fun s => s.one)
  · intro x hx
    have a := h x (j (u (v hx)))
    have b := ei x (u (v hx))
    simp only [relaxed] at a
    omega
  intro F hF A a eF
  apply splitColumn (fun s => s.two)
  · intro x hx
    have b := h x (j (u (v (a hx))))
    have d := eg x (v (a hx))
    simp only [relaxed] at b
    omega
  intro G hG B b eG
  apply splitColumn (fun s => s.three)
  · intro x hx
    have d := h x (j (u (v (a (b hx)))))
    have f := ec x (a (b hx))
    simp only [relaxed] at d
    omega
  intro C hC D d eC
  have eq (s : Marked) (hs : s ∈ D) : s=⟨⟨k,i,g,c⟩,F,G,C⟩ := by
    rw [←(h s (j (u (v (a (b (d hs))))))).1,←ei s (u (v (a (b (d hs))))),
      ←eg s (v (a (b (d hs)))),←ec s (a (b (d hs))),←eF s (b (d hs)),←eG s (d hs),←eC s hs]
  apply oneColumn _ eq
  intro x hx
  have ok := hw x (mem_filter.mp (j (u (v (a (b (d hx))))))).1
  rw [eq x hx] at ok ⊢
  exact ok

def eligible (W : Occupancy) : Occupancy := fun k i g c F G C =>
  if i<F then 0 else W k i g c F G C

theorem projectedTotal (q : ℕ) (W : Occupancy) (S : Machine.State) (hs : S.valid q)
    (hw : ∀ s ∈ S.retained,S.fineWeight s ≤ weight W s) (k : ℕ) :
    Limit.totals S.retained S.fineWeight k ≤ gross (eligible W) q k := by
  apply grossBound
  · intro s h
    have e := hs s h
    simp only [Sound,relaxed] at e ⊢
    exact ⟨e.1,e.2.2⟩
  intro s h
  have e := (hs s h).2.1
  unfold weight eligible
  rw [if_neg (Nat.not_lt.mpr e)]
  exact hw s h

#print axioms projectedTotal
