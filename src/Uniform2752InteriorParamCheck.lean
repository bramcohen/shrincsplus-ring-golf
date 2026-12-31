import Uniform2752InteriorParamPayment
import Uniform2752InteriorParamOffset

/-! Physical sources at the priced pairs. See InteriorSeeded2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Arrival
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open _root_.Alias29.Digest (Ticket)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Bands.Boundary Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
variable {k : Fin 3} {q : ℕ} {c : Case} {f : Kernel}
    {g : ℕ → ℚ} {w : ℕ → State → State → ℚ}

structure Quoted (S : Source k q) (c : Case) (u : Program.Trace State 11)
    (g : ℕ → ℚ) (w : ℕ → State → State → ℚ)
    (B : Fin 11 → Type) [∀ i, Fintype (B i)] where
  law : ∀ i, StringLaw (B i)
  fit : ∀ i, (law i).price ≤ rowWeight u (program (16*2^k.val) q (guardRate g) w) i
  code : Desc k q → Bucket q → Ticket → ∀ i, B i
  price : ∀ z : ∀ i, B i, ∀ initial ∈ powersetCard u.1.2.2.1.val (univ : Finset (Fin q)),
        ∀ o : Offsets, ∃ cost,
          TokenSlice k (splitDraw S.family c u code (pairOf (offsets k)) z (initial,o)) cost ∧
          cost ≤ ((16*2^k.val-1 : ℕ) : ℚ)^(q-u.1.2.2.1.val) *
            guardCost (g (finalState u).2.1.val) (finalState u).2.2.1.val o *
              ∏ i, (law i).weight (z i)

theorem sourceSlices {S : Source k q} {u : Program.Trace State 11}
    (live : supported S.family c u) {B : Fin 11 → Type} [∀ i, Fintype (B i)]
    (d : Quoted S c u g w B) :
    Nonempty (Slices S.family c (program (16*2^k.val) q (guardRate g) w) u B
      (Finset (Fin q) × Offsets)) :=
  ⟨((guardStrings (g := g) (w := w) S.bounds live (offsets k) d.law d.fit d.code d.price).rows live).toSlices⟩

structure ExactSource (S : Source k q) (c : Case) where
  p : Inputs
  rate : ℕ → ℚ
  w : ℕ → State → State → ℚ
  phys : PhysicalRow
  H : ℕ → ℕ → ℕ → ℚ
  firstDate : Fin 11
  atDate : firstDate.val = c.2.2 / 4
  ends : Ends (16*2^k.val) q p (guardRate rate)
  pos : ∀ a, 0 ≤ rate a
  fit : EntryFit p.den p.blocks phys
  mix : MixFit p.front p.blocks H
  nn : ∀ b s x, b < 11 → 0 ≤ w b s x
  slices : ∀ u : Program.Trace State 11, supported S.family c u →
    ∃ (B : Fin 11 → Type) (_ : ∀ i, Fintype (B i)),
      Nonempty (Quoted S c u rate w B)
  first : ∀ s, PhysicalDate phys H p
    (scaled (program (16*2^k.val) q (guardRate rate) w) firstDate handoff) addr firstDate.val s
  other : ∀ b, b < 11 → b ≠ firstDate.val → ∀ s,
    PhysicalDate phys H p (program (16*2^k.val) q (guardRate rate) w) addr b s

structure SourceCheck (S : Source k q) (c : Case) (f : Kernel) extends ExactSource S c where
  recur : RecurTarget p.den p.front p.T0 p.T4 p.blocks p.initial
  eval : p.roundedValue = some (f k q c (previous k q c))

theorem ExactSource.bound {S : Source k q} (d : ExactSource S c) :
    avg (fun b => avg (S.family.toPaths.sched selected c b)) ≤
      handoff * (d.p.exactValue / ((16 * 2^k.val : ℚ)^q * 2^200)) := by
  refine schedule_exact d.firstDate _ d.ends S.size (guardRate_nonneg d.pos) d.fit d.mix d.nn
    (full_of_slices (guardRate_nonneg d.pos) ?_) d.first d.other
  intro u
  by_cases live : supported S.family c u
  · obtain ⟨B,fin,⟨x⟩⟩ := d.slices u live
    exact ⟨B,fin,Finset (Fin q) × Offsets,sourceSlices live x⟩
  · exact ⟨fun _ => Unit,inferInstance,Empty,inactive live _ d.nn⟩

theorem SourceCheck.bound {S : Source k q} (d : SourceCheck S c f) :
    avg (fun b => avg (S.family.toPaths.sched selected c b)) ≤ handoff * kernelCost f k q c := by
  refine d.toExactSource.bound.trans ?_
  unfold kernelCost
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (d.p.rounded d.recur d.eval) (by positivity))
    (by norm_num [handoff])

#print axioms ExactSource.bound
#print axioms sourceSlices
#print axioms SourceCheck.bound
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
