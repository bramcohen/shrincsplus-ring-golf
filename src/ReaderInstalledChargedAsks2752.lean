import ReaderInstalledLiveFees2752
import ReaderUpperCells2752

/-! Charged packets of the physical walk. See InstalledSuffixClamp2752.md. -/
namespace Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees
open Finset ShrincsGolf OracleComp
open Uniform2754.Compiler Uniform2754.Compiler.Tape Uniform2754.Compiler.Tape.ReaderService
open Uniform2754.Compiler.Tape.Outer.Joint.ExtMeter (actionTable2752)
open Uniform2754.Menu.Transport.QueueSite Uniform2754.Menu.Transport.QueueSite.Layout
open Uniform2752.Reader.Prep (Draw)
open Short2755.Windows (floorQ)
open Short2755.Primary.RootGame.Alias29.External.Projection (frame)
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid
open Short2755.Primary.RootGame.Alias29.External.Strong2754P.ReaderCharge.Log.CappedGrid.Sampling
open _root_.Alias29.U2752 (images2752)
open _root_.Alias29.TableRun
open Channel Channel.Live
open scoped Classical BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 2800000
set_option exponentiation.threshold 10000

def chargedSnap {sz : Sizes} {K : Type} : Snapshot sz K → Prop
  | some ((.ask q _, es), _) => frame q = none ∧ (q = padding ∨ cached q es = none)
  | _ => False

private theorem unframed_of_low_ne_three {q : Query} (other : q.2.toNat % 256 ≠ 3) :
    frame q = none := by
  apply _root_.Alias29.Shortage.Replay.plain
  rw [qLow_eq]
  intro low
  have mod : q.2.toNat % 65536 % 256 = q.2.toNat % 256 :=
    Nat.mod_mod_of_dvd _ (by decide)
  apply other
  rw [← mod, low]
  decide

variable {Ω V : Type} [Fintype Ω] {Q : ℕ} {D : Finset Query}
  (B : Draw Ω Empty V (Q - 6) D) (GD : GridData images2752.sizes Empty V {ω : Ω // B.usable ω})
  (ω : {ω : Ω // B.usable ω})

def chargedAsks : Finset ℕ :=
  (Finset.range (Q - 6)).filter fun n => chargedSnap
    (some (Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) n))

theorem r6Kind_mem_chargedAsks
    (upper : ∀ q ∈ (GD.U ω).cells, q.2.toNat % 256 ≠ 3)
    {i : ℕ} (hi : i < Q - 6) {k : LiveKind} (hit : r6Kind B GD ω i = some k) :
    i ∈ chargedAsks B GD ω := by
  unfold chargedAsks
  refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩
  change chargedSnap (some (Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i))
  by_cases seed : First (states (B.labels ω) (gridServiceP GD.Δ B.suffix ω)
      (B.tree ω) (Q - 6) ⟨i,hi⟩)
  · change First (some (Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i)) at seed
    generalize eq : Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i = s at seed ⊢
    obtain ⟨⟨node,es⟩,rel⟩ := s
    cases node with
    | ask q next => exact ⟨unframed seed.1,.inr seed.2⟩
    | done _ => exact seed.elim
    | sign _ _ => exact seed.elim
  by_cases star : Star (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i
  · obtain ⟨es,next,rel,eq⟩ := star
    rw [eq]
    exact ⟨padding_unframed, .inl rfl⟩
  by_cases mid : HitMid (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) (GD.M ω) (GD.hid ω) i
  · obtain ⟨q,next,es,rel,r,eq,cache,decode,_⟩ := mid
    have low : q.2.toNat % 256 = 231 := by
      by_contra off
      rw [mdecode_none (GD.M ω) off] at decode
      cases decode
    change Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i = _ at eq
    rw [eq]
    exact ⟨unframed_of_low_ne_three (by rw [low]; decide),.inr cache⟩
  have chargeDeep (deep : DeepEvent (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) i) :
      chargedSnap (some (Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i)) := by
    obtain ⟨q,next,es,rel,c,_,eq,cache,decode,_⟩ := deep
    have low : q.2.toNat % 256 = 231 := by
      rw [← (deepAt_some _ decode).2.2]
      exact deep_low c
    change Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i = _ at eq
    rw [eq]
    exact ⟨unframed_of_low_ne_three (by rw [low]; decide),.inr cache⟩
  by_cases deep : DeepEvent (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) i
  · exact chargeDeep deep
  by_cases low : HitDQ (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) (GD.Q ω) (GD.zavail ω) i
  · rcases low with hd | ⟨q,next,es,rel,r,eq,cache,decode,_⟩
    · exact chargeDeep hd
    have byte : q.2.toNat % 256 = 231 := by
      by_contra off
      rw [qdecode_none (GD.Q ω) off] at decode
      cases decode
    change Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i = _ at eq
    rw [eq]
    exact ⟨unframed_of_low_ne_three (by rw [byte]; decide),.inr cache⟩
  by_cases up : HitUp (GD.Δ ω) (B.labels ω) (B.tree ω) (B.suffix ω) (GD.U ω) i
  · obtain ⟨q,next,es,rel,eq,cache,mem,_⟩ := up
    change Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) i = _ at eq
    rw [eq]
    exact ⟨unframed_of_low_ne_three (upper q mem),.inr cache⟩
  simp [r6Kind, hi, seed, star, mid, deep, low, up] at hit

theorem rowFee_le_chargedCount
    (upper : ∀ q ∈ (GD.U ω).cells, q.2.toNat % 256 ≠ 3) :
    rowFee (r6Row B GD ω) (Q - 6) ≤ ((chargedAsks B GD ω).card : ℚ) * floorQ := by
  unfold rowFee
  have sumCard : ((chargedAsks B GD ω).card : ℚ) * floorQ =
      ∑ n ∈ Finset.range (Q - 6),
        if chargedSnap (some (Run (gridServiceP GD.Δ B.suffix ω) (B.tree ω) (B.labels ω) n))
        then floorQ else 0 := by
    unfold chargedAsks
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [sumCard]
  refine Finset.sum_le_sum fun n mem => ?_
  have hi := Finset.mem_range.mp mem
  unfold r6Row
  cases hit : r6Kind B GD ω n with
  | none =>
    have fee : (actionTable2752 0).fee = 0 := by decide +kernel
    rw [fee]
    split
    · unfold floorQ
      positivity
    · exact le_refl _
  | some k =>
    have member := r6Kind_mem_chargedAsks B GD ω upper hi hit
    unfold chargedAsks at member
    have paid := (Finset.mem_filter.mp member).2
    rw [if_pos paid]
    cases k <;> decide +kernel

#print axioms chargedSnap
#print axioms chargedAsks
#print axioms r6Kind_mem_chargedAsks
#print axioms rowFee_le_chargedCount
end
end Uniform2754.Compiler.Tape.Outer.Joint.ExtMeterB.Seed.Population.Nonce.Installed.LiveFees
