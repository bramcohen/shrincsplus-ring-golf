import Uniform2754OutsideTripleExceptionBind
import Uniform2754OutsideTripleFiveLocal
import Uniform2754OutsideTripleExceptionGroup
import Uniform2754OutsideTripleLoadBandBlocked
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 25000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {W : Bucket n → ℚ}

theorem classAlias {x : Ticket} (paid : ClassAt k t r false x) :
    AliasSite ((Event.path k x).site (t+1)) ((Event.path k r).site (t+1)) := by
  rw [(Event.path k r).follows t]
  unfold ClassAt firstFrame Sibling at paid
  cases u : (Event.path k r).dir t <;>
    simp [u,FrameOf.atSite,Geometry.orient,Geometry.size,AliasSite,Geometry.same,
      _root_.Short2755.Primary.RootGame.Alias29.step] at paid ⊢ <;> omega

private theorem feeCap : ∀ m b : Fin 5, 1 ≤ m.val →
    (b.val ≤ m.val ∨ (m.val=1 ∧ b.val ≤ 2)) →
    128 * omitFee b.val 0 0 ≤ (1+2*m.val)*scale := by decide +kernel

theorem syntheticSkip (F B : Finset (Fin n)) (v : Bucket n) (pos : ∀ a,0 ≤ W a)
    (pin : ∀ i ∈ F, Fixed W i (v i)) (prices : remainingRates k t r W F)
    (sub : B ⊆ F) (paid : ∀ i ∈ B,ClassAt k t r false (v i))
    (unpaid : ∀ i ∈ F, i ∉ B → ClassAt k t r true (v i))
    (m : ℕ) (lo : 1 ≤ m) (hi : m ≤ 4) (limit : B.card ≤ m ∨ (m=1 ∧ B.card ≤ 2))
    (ht : t < 44) (hn : n ≤ 28) :
    mass W (fun a => repair t k n a r) ≤ (1/128 + (m:ℚ)/64) * ∑ a,W a := by
  have rates : OtherRates k t r W F := by
    intro e he _
    obtain ⟨p,nn,cost,loc⟩ := prices e he
    exact ⟨p,nn,(sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ => nn j)).trans cost,loc⟩
  have apart : Apart k t r v F := by
    intro i hi b z hb hz le hit
    by_cases mem : i ∈ B
    · exact blockedLate (classAlias (paid i mem)) hb hz le hit
    obtain ⟨e,u,g,here⟩ := hit
    have h := g.1
    unfold denseStart at h
    rw [nearToken (unpaid i hi mem) u here] at h
    change (512:ℤ) < (↑(b*12):ℤ)+37 at h
    omega
  have pay := omitContinue certified pos apart (fun ok => otherRow pos rates ok)
    0 0 .start le_rfl B sub (by omega)
  have fee : (certified.fee B.card 0 0:ℚ) ≤ (scale:ℚ) * (1/128 + (m:ℚ)/64) := by
    have z : 128 * certified.fee B.card 0 0 ≤ (1+2*m)*scale :=
      feeCap ⟨m,by omega⟩ ⟨B.card,by omega⟩ lo limit
    have cap : (128:ℚ) * certified.fee B.card 0 0 ≤ (1 + 2*(m:ℚ)) * (scale:ℚ) := by
      exact_mod_cast z
    linarith only [cap]
  apply le_of_mul_le_mul_left _ (by unfold scale; positivity : (0:ℚ) < scale)
  rw [←mul_assoc,←emptyHistory k t r W]
  refine le_trans ?_ (pay.trans (mul_le_mul_of_nonneg_right fee
    (sum_nonneg (fun _ _ => ite_nonneg (pos _) le_rfl))))
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  unfold mass
  apply sum_le_sum
  intro a _
  split
  · rename_i event
    by_cases weight : W a = 0
    · simp [weight]
    have yes : omitPending v F B k t r univ [] 0 0 a := by
      refine ⟨by simp [realizes],?_⟩
      intro b _ hb clear
      obtain ⟨e,he,hit,i,here⟩ := denseCover event ht hn hb
      refine ⟨e,he,hit,Or.inl rfl,i,mem_sdiff.mpr ⟨mem_univ _,?_⟩,here⟩
      intro paid
      have eq : a i = v i := by by_contra ne; exact weight (pin i paid a ne)
      rw [eq] at here
      by_cases belongs : i ∈ B
      · exact clear i belongs ⟨e,he,hit,here⟩
      have h := hit.1
      unfold denseStart at h
      rw [nearToken (unpaid i paid belongs) he here] at h
      change (512:ℤ) < (↑(b*12):ℤ)+37 at h
      omega
    rw [if_pos yes]
  exact ite_nonneg (pos a) le_rfl

#print axioms syntheticSkip
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
