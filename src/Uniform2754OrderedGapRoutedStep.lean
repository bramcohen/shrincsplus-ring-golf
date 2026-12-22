import Uniform2754OrderedGapRouteBatch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
open Contacts Paths Batch Finset _root_.Alias29 _root_.Alias29.PairLite
open _root_.Uniform2754.Small.Packed.Columns
open Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 15000

variable {s m n u a : ℕ} {i : Bool} {w : Paired.Window}
    {v : ℕ → ℕ} {A : ℕ → ℕ → ℕ} {W : ℕ → Paired.Window}


variable {α : Type} {P : Policy}

abbrev cells (S : Finset α) (m : α → ℕ) := S.sigma (fun j => range (m j))

theorem routed_step (S : Finset α) (m : α → ℕ) (U : α → Paired.Window)
    (X : α → ℕ) (I L : α → Bill) (T : Finset Paired.Window) (t : Paired.Window → ℕ → ℕ)
    (steps : ∀ j ∈ S, Step n u a P (I j) (fun F D =>
      delivered n (m j) (X j) (U j) F + L j F D))
    (h : Routing n (cells S m) (fun j => U j.1) (fun j => X j.1) (fun j => j.2) T t) :
    Step n u a P (fun F D => ∑ j ∈ S, I j F D)
      (fun F D => (∑ q ∈ T, arrival q (t q) F) + ∑ j ∈ S, L j F D) := by
  intro F D dn dm cap
  refine le_trans (sum_le_sum fun j hj => steps j hj F D dn dm cap) ?_
  dsimp only
  rw [sum_add_distrib]
  have b := h.bound F (fun i w => (cap i w).1)
  rw [cells,sum_sigma] at b
  exact add_le_add b le_rfl

theorem reserve_fit {r X mask k : ℕ} (hr : r < m) {d : ℕ} (hd : d < 4*(k+r+1)) :
    _root_.Uniform2754.Small.Packed.limb _root_.Uniform2754.Small.Packed.Columns.base
      (X &&& reserveMask (Book.offset k m) mask) (Book.offset k r+d) < 2^232 := by
  apply reserve_cap
  have h := (Book.increasing k).monotone hr
  rw [Book.step] at h
  omega

#print axioms routed_step
#print axioms reserve_fit

end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Forward
