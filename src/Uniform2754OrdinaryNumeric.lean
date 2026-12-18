import Uniform2754OrdinarySelected
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Ordinary2754.Second Full2754.Positive
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {H : Type} [Fintype H] [DecidableEq H] {q z : ℕ} {w : Path}
  {r : H → Choice} {b : H → Run} {a : H → Path} {m : Paired.Mask} {d : Fin 4}


open Discount (Selection)
abbrev Terminal (H : Type) := Option H → Finset H → (H → ℕ) → ℚ

def numerical (q z : ℕ) (d : Fin 4) (r : H → Choice) (b : H → Run)
    (s : Selection) (B : Terminal H) :=
  let D := ∑ j,withheld d (r j)
  let U := openOwners r b
  priceTree s.first (B none) s.depth 254 U
    (Ordinary2754.Second.need q z (28+d.val+1) 512 - D) ∅ (fun _ => 0) +
    ∑ y ∈ U,priceTree s.first (B (some y)) s.depth 254 (U.erase y)
      (256-Wave.window q z (36-(28+d.val+1)) 256-q*2-D) ∅ (fun _ => 0)

variable {X : Type}

def terminalSum (q z : ℕ) (d : Fin 4) (m : Paired.Mask) (r : H → Choice)
    (b : H → Run) (p : X → H → Path) (w : Path) (s : Selection)
    (R : Finset X) (V : Finset H) :=
  ∑ x ∈ R, laterMass s.early s.fuel7 q z d m r b (p x) w V * nextBill (p x) w
    (fun y => Draws.retain8 q z b y s.late s.fuel8 [0,1,2,3])

theorem numericalBound (p : X → H → Path) (W : Finset X)
    (s : Selection) (B : Terminal H) (scale : ℚ)
    (near : ∀ S V P f,ValidGroup (fun x => nearHit (p x) w (28+d.val)) (openOwners r b) W S V P f →
      terminalSum q z d m r b p w s P V ≤ scale * B none V f)
    (far : ∀ y ∈ openOwners r b, ∀ S V P f,
      ValidGroup (fun x => farHit (p x) w (28+d.val)) ((openOwners r b).erase y)
        (W.filter fun x => markAt (p x y) w (28+d.val) 0 0) S V P f →
      terminalSum q z d m r b p w s P (insert y V) ≤ scale * B (some y) V f) :
    totalBill s.early s.fuel7 q z d m r b p w s.first s.depth
      (fun y => Draws.retain8 q z b y s.late s.fuel8 [0,1,2,3]) W ≤
      scale * numerical q z d r b s B := by
  unfold totalBill numerical
  dsimp only
  rw [mul_add,mul_sum]
  apply add_le_add
  · exact priceTreeBound _ (terminalSum q z d m r b p w s) _ scale near _ _ _
      ⟨by simp,by simp,Subset.refl _,by simp,by simp⟩
  apply sum_le_sum
  intro y hy
  exact priceTreeBound _ (fun R V => terminalSum q z d m r b p w s R (insert y V))
    _ scale (far y hy) _ _ _ ⟨by simp,by simp,Subset.refl _,by simp,by simp⟩
#print axioms numericalBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
