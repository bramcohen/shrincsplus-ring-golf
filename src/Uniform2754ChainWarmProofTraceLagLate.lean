import Uniform2754ChainWarmProofTraceLagSparse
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

def shareD (d : Fin 4) : Fin 4 := if d.val ≤ 1 then 0 else 2

def ageTerm (q : ℕ) (d : Fin 4) (r : Marked) (p a t lag : ℕ) (z : Turn) :=
  let e := issue q (shareD d) r 0 z
  if e.arrivals = a ∧ e.late = t ∧ lag ≤ e.recent then ages e q p (e.recent-lag) else 0

def lateNumerator (q : ℕ) (d : Fin 4) (r : Marked) (p a t lag : ℕ) :=
  let w := r.step 0 0 0 0 0
  let b := q-w.base.size
  ∑ z ∈ Send.allowed w b, edge w b z * ageTerm q d r p a t lag z

theorem sameAge (q : ℕ) (d : Fin 4) (r : Marked) (j p i : ℕ) (z : Turn) :
    ages (issue q d r j z) q p i = ages (issue q (shareD d) r 0 z) q p i := by
  unfold ages issue receipt shareD
  dsimp only
  unfold oldBound
  split <;> simp_all

theorem lagTerm {q p : ℕ} (d : Fin 4) (r : Marked) (x : Shared.Label) (k : LagKey)
    (hx : r.base.lit = x.1) (hk : allowedLag q 26 x.1 x.2.1 p k) (z : Turn) :
    (if (issue q d r k.2.1 z).arrivals < 26 then
      lagMatch q d x p k (issue q d r k.2.1 z) else 0) =
    ((p.factorial:ℚ)/2048^p) * (ageTerm q d r p k.2.2.1 k.2.2.2 k.1 z:ℚ) := by
  let e := issue q d r k.2.1 z
  have hf : e.follow = k.2.1 := rfl
  have hc : e.count = x.1 := hx
  have hl : (e.cell q d 0).limit = capAt q (e.follow+e.arrivals) := rfl

  have eq : ageTerm q d r p k.2.2.1 k.2.2.2 k.1 z =
      if e.arrivals = k.2.2.1 ∧ e.late = k.2.2.2 ∧ k.1 ≤ e.recent
      then ages e q p (e.recent-k.1) else 0 := by
    dsimp only [e]
    rw [sameAge]
    rfl
  change (if e.arrivals < 26 then lagMatch q d x p k e else 0) = _
  rw [eq]
  obtain ⟨_,hb,_,hu,he⟩ := hk
  unfold lagMatch
  by_cases h : e.arrivals = k.2.2.1 ∧ e.late = k.2.2.2 ∧ k.1 ≤ e.recent
  · have heq : (e.follow,e.arrivals,e.late) = k.2 := Prod.ext hf (Prod.ext h.1 h.2.1)
    rw [if_pos (by omega : e.arrivals < 26),
      if_pos ⟨hc,by rw [hl,hf,h.1,he],by omega,heq,h.2.2⟩, if_pos h]
    simp [constant]
  rw [if_neg h,Nat.cast_zero,mul_zero]
  split
  · split
    next hh =>
      have h₁ := congrArg (fun x => x.2.1) hh.2.2.2.1
      have h₂ := congrArg (fun x => x.2.2) hh.2.2.2.1
      exact False.elim (h ⟨h₁,h₂,hh.2.2.2.2⟩)
    rfl
  rfl

theorem lateEq {q p : ℕ} (d : Fin 4) (r : Marked) (x : Shared.Label) (k : LagKey)
    (hx : r.base.lit = x.1) (hk : allowedLag q 26 x.1 x.2.1 p k) :
    selected q 26 d r k.2.1 x p k =
      (p.factorial:ℚ)/2048^p * (lateNumerator q d r p k.2.2.1 k.2.2.2 k.1:ℚ) := by
  have hs : (r.step k.2.1 0 0 0 0).base.size = (r.step 0 0 0 0 0).base.size := by
    have h := hk.1
    simp only [Marked.step,Counts.advance,Counts.size]
    omega
  simp only [selected,lateNumerator,hs,Nat.cast_sum,Nat.cast_mul,mul_sum]
  apply sum_congr rfl
  intro z _
  exact (congrArg (fun w : ℚ => (edge (r.step 0 0 0 0 0) (q-(r.step 0 0 0 0 0).base.size) z:ℚ)*w) (lagTerm d r x k hx hk z)).trans (mul_left_comm ..)

#print axioms lateEq
