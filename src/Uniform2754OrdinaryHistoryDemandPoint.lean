import Uniform2754OrdinaryHistoryWindow
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

variable {w a : Path} {f : FrameOf} {d t i j : ℕ}

theorem sharedNear {x y : Site}
    (left : f.atSite i x (1024+size i)) (right : f.atSite i y (size i)) :
    step x (f.turnBit true) = step y (f.turnBit false) := by
  have l := f.stepSite left true
  have r := f.stepSite right false
  apply Fin.ext
  cases h : f.reverse <;>
    simp only [FrameOf.atSite,Geometry.same,orient,h,if_true,Bool.false_eq_true,if_false,
      Bool.toNat_true,Bool.toNat_false,Nat.cast_one,Nat.cast_zero] at l r <;> omega

theorem residue (f : FrameOf) (d : ℕ) (x : Site) : ∃ y : ℕ,y < 2049 ∧ f.atSite d x y := by
  let z := orient f.reverse f.site.val x.val d
  refine ⟨(z%2049).toNat,by omega,?_⟩
  change z%2049=(((z%2049).toNat:ℤ)%2049)
  omega

theorem legalAt (origin : f.atSite 0 (w.site t) 1)
    (hd : 2 ≤ d) (bit : Bool) (early : d ≤ 9 → bit=false ∧ Demand a w (t+d)) :
    ∃ y : ℕ, legal d bit.toNat y ∧ f.atSite d (a.site (t+d)) y := by
  have b : bit.toNat ≤ 1 := by cases bit <;> decide
  by_cases h : d ≤ 9
  · obtain ⟨rfl,e⟩ := early h
    obtain ⟨y,m,v⟩ := demandWindow origin (by omega : 1 ≤ d) e
    have low : 2^d ≤ 512 := (Nat.pow_le_pow_right (by decide : 0 < 2) h).trans (by decide)
    have lim : y < 2049 := by unfold window at m;rw [pow_succ] at m;omega
    exact ⟨y,⟨hd,b,lim,fun _ => ⟨rfl,m⟩⟩,v⟩
  obtain ⟨y,m,v⟩ := residue f d (a.site (t+d))
  exact ⟨y,⟨hd,b,m,fun z => (h z).elim⟩,v⟩

theorem request {X : Type} (p : X → Path) (k : Fin 3) (r : Ticket)
    (s : Fin 3) (hd : 2 ≤ d) (bit : Bool)
    (early : d ≤ 9 → bit=false ∧ Demand a (Event.path k r) (j+1+d))
    {age : ℕ} (lo : age ≤ d) (limit : j+1+d ≤ 44) :
    ∃ u ∈ choices (far s) (near s) (clip age),∀ (i : Fin 3) (S T : Finset X) (M : ℚ),
      Sparse p blank S (j+1+level (far s) (near s) i) M → T ⊆ S →
      (∀ l ∈ T,(firstFrame k r j).atSite (level (far s) (near s) i)
        ((p l).site (j+1+level (far s) (near s) i)) (startSite (near s) bit.toNat i)) →
      (∀ l ∈ T,(p l).site (j+1+d) = a.site (j+1+d)) →
      Sparse p blank T (j+1+d) (M * charge u i) := by
  obtain ⟨y,e,dest⟩ := legalAt (anchor k r j) hd bit early
  obtain ⟨u,hu,pay⟩ := headFamily (shapes s) e lo limit (firstFrame k r j) p
  refine ⟨u,hu,?_⟩
  intro i S T M old sub start stop
  exact pay i S T M old sub start (fun l hl => by rw [stop l hl];exact dest)

#print axioms sharedNear
#print axioms request
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
