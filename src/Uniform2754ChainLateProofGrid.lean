import Uniform2754ChainLateProofSnapshot
import Uniform2754ChainLateProofSelect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
open Contacts Batch Finset Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n j : ℕ} {k : Fin 3} {x : Ticket}

variable (v : Population k n j x)

def exactSnapshot : Snapshot v :=
  let keep := (premiumSelection v).choose
  let b := j-j%4
  { keep := keep
    distinct := (premiumSelection v).choose_spec.2.1
    w := (v.C ∪ window v b (j+1)).card
    X := (window v (b-4) b).card
    Y := (window v (b-8) (b-4)).card
    Z := (window v (b-12) (b-8)).card
    tx := (keep ∩ oddGap v (b-4) b).card
    ty := (keep ∩ oddGap v (b-8) (b-4)).card
    tz := (keep ∩ oddGap v (b-12) (b-8)).card
    current := le_rfl
    x₁ := le_rfl
    x₂ := le_rfl
    x₃ := le_rfl
    y₁ := le_rfl
    y₂ := le_rfl
    y₃ := le_rfl }

theorem bitsOf (a : Snapshot v) (l u : ℕ) (h : l%4=0) (span : u ≤ l+4) :
    (a.keep ∩ oddGap v l u).card ≤ 1 := by
  rw [←leave_tag]
  exact leave_single v a.keep a.distinct l u h span

def grid (n : ℕ) : Finset Profile :=
  ((range (n+1)) ×ˢ (range 4) ×ˢ (range 2)).image fun b => ⟨b.1,b.2.1,b.2.2⟩

theorem inGrid : (exactSnapshot v).profile ∈ grid n := by
  let a := exactSnapshot v
  let b := j-j%4
  have tx : a.tx ≤ 1 := bitsOf v a (b-4) b (by unfold b;omega) (by omega)
  have ty : a.ty ≤ 1 := bitsOf v a (b-8) (b-4) (by unfold b;omega) (by omega)
  have tz : a.tz ≤ 1 := bitsOf v a (b-12) (b-8) (by unfold b;omega) (by omega)
  refine mem_image.mpr ⟨(a.profile.recent,a.profile.high,a.profile.mid),?_,rfl⟩
  simp only [mem_product,mem_range,Snapshot.profile,packed]
  split_ifs <;> omega

#print axioms inGrid
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full
