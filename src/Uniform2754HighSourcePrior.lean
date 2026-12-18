import Uniform2754HighSourceStem
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Finset Batch Paired
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 22000

variable (k : Fin 3) {n : ℕ} (x : Ticket)
theorem earlierSurvivor (b : Bucket n) {j i : ℕ}
    (e : First (Event.tapes k b) (Event.path k x) (Event.digits ∘ b) (Event.digits x) i)
    (early : j < i) (small : Event.width k * 2^(j+1) ≤ 1024) :
    ∃ a, follows k x (b a) j ∧ (Event.turn (b a) j ≠ Event.turn x j ∨
      Event.digits x j ≤ Event.digits (b a) j) := by
  have l := e.1
  have hj : j<44 := by omega
  have dir := (e.2.2.2 j early).elim id (narrowDirect k x b j hj small)
  have p : Event.width k * 2^j ≤ 2049 := by rw [pow_succ,←mul_assoc] at small;omega
  rcases dir with ⟨a,d⟩|⟨a,d,u⟩
  · change (Event.path k (b a)).site (j+1)=_ at d
    rw [Path.follows] at d
    have v := narrowEdge k x (b a) j hj (by omega) _ _ d
    refine ⟨a,narrowFollow k x _ _ hj.le p v,Or.inl ?_⟩
    unfold Sibling at d
    rw [v] at d
    have w := stepChoice d
    change Event.turn (b a) j= !(Event.turn x j) at w
    simp [w]
  have v := narrowEdge k x (b a) j hj (by omega) _ _ d
  exact ⟨a,narrowFollow k x _ _ hj.le p v,Or.inr u⟩

theorem firstSurvival (i j : ℕ) (early : j < i) (small : Event.width k * 2^(j+1) ≤ 1024)
    (hi : i<44) :
    priceBoxes (firstRule k n x i hi).yes ≤ n * (1 / ((Event.width k:ℚ)*2^j)) := by
  rw [←(firstRule k n x i hi).pass.total]
  let B := fun (a : Fin n) (b : Bucket n) => follows k x (b a) j
  refine le_trans (bucketUnion _ univ B (fun _ => 1/((Event.width k:ℚ)*2^j)) ?_ ?_) ?_
  · intro b e
    obtain ⟨a,u,_⟩ := earlierSurvivor k x b e early small
    exact ⟨a,mem_univ _,u⟩
  · intro a _
    let H : Box n := fun c y => c=a → follows k x y j
    have z : B a=history H := by funext b;simp [B,history,H]
    rw [z,historyProb,prod_eq_single a]
    · simpa [H] using followMass k x j (by omega)
    · intro c _ ne
      simp [H,ne,probability,Masks.ind,avgConst]
    simp
  simp
#print axioms firstSurvival
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
