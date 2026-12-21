import Uniform2754HighSourceOrderedEventOrdEarlySelectSite
import Uniform2754HighSourceOrderedEventOrdEarlyValues

/-! Every guard of the checked list pays one unit on every nonzero
forest witness. The proof includes all intermediate count wires. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
open Finset RunChain ForestMass ForestJoint
open _root_.Uniform2754.EarlyReplay
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000

variable {path : ℕ → Site} {bit b : ℕ → Bool} (hp : ∀ t, path (t+1) = step (path t) (bit t))
  (hh : high bit = high b) (hb : ∀ i, 7 ≤ i → i ≤ 12 → bit i = b i)
  {xs : List _root_.Uniform2754.EarlyReplay.Label} {E : Field}
local notation "Q" => fullRoots path bit
local notation "W" => window path bit
local notation "L" => Arm.ordered path bit

include hp hh hb in
theorem tests_read (B : Blocks Q) (w : B.Witness) {k : ℕ} {r : Receipt} {ts : List (ℕ × ℕ)}
    (ha : w.1 ⊆ W) (hz : w.2.1 ∈ Arm.routes L)
    (hc : Choice.score w.1 (Arm.outcome Q E w.1 L w.2.1) ≠ 0)
    (ht : Skeleton.guards k b xs ts r) :
    ∀ g ∈ r.tests, Table.read (B.code (B.decodeAll path xs) w) (g.factor k) = k := by
  have one (t x : ℕ) (g : Guard) (h : Skeleton.guardCheck k (Skeleton.frames b) xs t x g) :
      Table.read (B.code (B.decodeAll path xs) w) (g.factor k) = k := by
    apply Skeleton.guard_read h
    intro hl hu hx
    rw [← Ref.frame_order hp hh hb,Ref.group_eq path _ t x hx]
    obtain ⟨d,hd,hf,hn⟩ := Ref.site_choice hp ha hz hc (t,Arm.point path t (x : Position)) hl
    exact ⟨d,hd,B.mask_values path w hf hn⟩
  have aux (l : List (ℕ × ℕ)) (gs : List Guard) (h : Skeleton.checkAll k (Skeleton.frames b) xs l gs) :
      ∀ g ∈ gs, Table.read (B.code (B.decodeAll path xs) w) (g.factor k) = k := by
    induction l generalizing gs with
    | nil =>
      cases gs with
      | nil => simp
      | cons => simp [Skeleton.checkAll] at h
    | cons p l ih =>
      obtain ⟨t,x⟩ := p
      cases gs with
      | nil => simp [Skeleton.checkAll] at h
      | cons g gs =>
        rw [Skeleton.checkAll,Bool.and_eq_true] at h
        intro a ha
        rcases List.mem_cons.mp ha with rfl | hm
        · exact one _ _ _ h.1
        exact ih _ h.2 a hm
  exact aux ts _ ht

#print axioms tests_read
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.EventObl.PinFlow.Route.Early.Blocks
