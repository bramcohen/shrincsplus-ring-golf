import Uniform2752InteriorParamMenu

/-! JointMenu2752. The event depends only on the base description. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Contacts Paths Batch Contacts.Sieve.Large Bands
open Short2755.Primary.RootGame.Alias29.Reentry
open _root_.Alias29.Digest (Ticket)
open Uniform2752InteriorBandSieveUpperRef (smallLoop small)
open scoped Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 20000

def varyingSource (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (v : Bucket q → Ticket → ℕ) : Source k q where
  size := hi
  get a r := onTape k a r (placement k a r) (menuAt q (v a r))
  facts a r e _ := tapeFacts lo hi (completeAtLoad q) e
    (placement k a r) (menuAt q (v a r))

variable {k : Fin 3} {q : ℕ} (lo : 4 ≤ q) (hi : q ≤ 28)

theorem baseFixed (v : Bucket q → Ticket → ℕ) (a : Bucket q) (r : Ticket) :
    ((varyingSource k q lo hi v).family.data a r).base =
      ((varyingSource k q lo hi (fun _ _ => 0)).family.data a r).base := by
  rfl

def caseMass (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28)
    (c : Case) (a : Bucket q) (r : Ticket) : ℚ :=
  Masks.ind (interiorD k q a r ∧ Helpers.A k q a r ∧
    (descKey ((varyingSource k q lo hi (fun _ _ => 0)).family.data a r).base).Matches
      selected k q c)

theorem caseBound (v : Bucket q → Ticket → ℕ) (c : Case) (a : Bucket q) (r : Ticket) :
    caseMass k q lo hi c a r ≤
      (varyingSource k q lo hi v).family.toPaths.sched selected c a r := by
  let S := varyingSource k q lo hi v
  unfold caseMass Masks.ind
  split
  · rename_i e
    refine (S.covers e.1 e.2.1).trans ?_
    change (∑ x, S.family.mass x a r) ≤
      ∑ x, if (descKey x).Matches selected k q c then S.family.mass x a r else 0
    refine sum_le_sum fun x _ => ?_
    by_cases nz : S.family.mass x a r = 0
    · simp only [nz, ite_self, le_refl]
    · have ev : S.family.E a r := ⟨e.1,e.2.1⟩
      rw [Family.mass, if_pos ev] at nz
      have key := (S.family.data a r).key_of_mass nz
      have hit : (descKey x).Matches selected k q c := by
        rw [key]
        change (descKey ((varyingSource k q lo hi v).family.data a r).base).Matches selected k q c
        rw [baseFixed lo hi v a r]
        exact e.2.2
      rw [if_pos hit]
  · exact S.family.toPaths.nonneg selected c a r

theorem casePositive (c : Case) (a : Bucket q) (r : Ticket) :
    0 ≤ caseMass k q lo hi c a r := by
  unfold caseMass Masks.ind
  split <;> norm_num

theorem caseCover (a : Bucket q) (r : Ticket)
    (e : interiorD k q a r) (ok : Helpers.A k q a r) :
    1 ≤ ∑ c ∈ cases selected k q, caseMass k q lo hi c a r := by
  let S := varyingSource k q lo hi (fun _ _ => 0)
  obtain ⟨c,⟨hc,hit⟩,_⟩ := PathKey.unique (S.family.valid a r ⟨e,ok⟩) selected
    (by omega : 0 < q)
  refine le_trans ?_ (single_le_sum (f := fun c => caseMass k q lo hi c a r)
    (fun c _ => casePositive lo hi c a r) hc)
  unfold caseMass Masks.ind
  rw [if_pos ⟨e,ok,hit⟩]

theorem menuPair {f : Kernel}
    (k : Fin 3) (i : Fin 28) (lo : 4 ≤ i.val + 1)
    (cert : ∀ c ∈ cases selected k (i.val+1), ∃ v : Bucket (i.val+1) → Ticket → ℕ,
      Nonempty (SourceCheck (varyingSource k (i.val+1) lo i.isLt v) c f)) :
    W k (i.val+1) * prob (i.val+1) (fun a r =>
      interiorD k (i.val+1) a r ∧ Helpers.A k (i.val+1) a r) ≤ handoff * exactPair f k (i.val+1) := by
  let q := i.val+1
  let s := caseMass k q lo i.isLt
  have h : prob q (fun a r => interiorD k q a r ∧ Helpers.A k q a r) ≤
      ∑ c ∈ cases selected k q, avg (fun a => avg (s c a)) := by
    unfold prob
    rw [← avg_fsum]
    refine avgMono fun a => ?_
    rw [← avg_fsum]
    refine avgMono fun r => ?_
    unfold Masks.ind
    split_ifs with hE
    · exact caseCover lo i.isLt a r hE.1 hE.2
    · exact sum_nonneg fun c _ => casePositive lo i.isLt c a r
  rw [exactPair,mul_left_comm handoff]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) (W_nonneg k q)
  rw [pairY,Nat.cast_sum,Finset.sum_div,Finset.mul_sum]
  refine sum_le_sum fun c hc => ?_
  obtain ⟨v,⟨d⟩⟩ := cert c hc
  refine le_trans ?_ d.bound
  exact avgMono fun a => avgMono fun r => caseBound lo i.isLt v c a r

theorem varyingJoint {f : Kernel}
    (checks : ∀ (k : Fin 3) (q : ℕ) (lo : 4 ≤ q) (hi : q ≤ 28),
      ∀ c ∈ cases selected k q, ∃ v : Bucket q → Ticket → ℕ,
        Nonempty (SourceCheck (varyingSource k q lo hi v) c f))
    (price : 257 * exactSum f ≤ 572283269120) :
    2^20 * Ordinary2754.Triple.Repair.Lag.Physical.totalCost
      Ordinary2754.Triple.Repair.Lag.Physical.exactRows ≤ 2530580843 := by
  have bound := joint_of_rows Helpers.A Helpers.B₁ Helpers.B₂ Helpers.B₃ Helpers.B₄
    Helpers.h₁ Helpers.h₂ Helpers.h₃ Helpers.h₄ Helpers.cover
    (fun k q => (spillTicks k q : ℚ)) (fun k q => handoff * exactPair f k q)
    spill_ceil (fun k i lo => by
      exact menuPair k i lo (checks k _ lo i.isLt)) (exactTotal price)
  linarith only [bound]

#print axioms baseFixed
#print axioms caseBound
#print axioms casePositive
#print axioms caseCover
#print axioms menuPair
#print axioms varyingJoint
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
