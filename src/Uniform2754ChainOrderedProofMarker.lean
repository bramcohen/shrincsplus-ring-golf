import Uniform2754ChainOrderedProofPhysical
import Uniform2754HighSourceExposure
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover

variable {k : Fin 3} {r : Ticket} {g : List Tile} {j n : ℕ}

theorem routeAge {h cap n : ℕ} {l r : ℤ} {g : List Tile} (w : g ∈ routes h cap n l r) :
    ∀ z ∈ g, z.1 < cap := by
  induction n generalizing g l r with
  | zero =>
    rw [routes] at w
    split at w
    · simp [List.mem_singleton.mp w]
    simp at w
  | succ n ih =>
    rw [routes,List.mem_flatMap] at w
    obtain ⟨i,hi,h⟩ := w
    split at h
    · obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp h
      exact List.forall_mem_cons.mpr ⟨List.mem_range.mp hi,ih ht⟩
    simp at h

theorem inTime {m : Fin 9} (h : g ∈ filtered k n j m) :
    ∀ z ∈ g, j+1+z.1 ≤ 45 := by
  have a := (mem_filter.mp h).1
  rw [OrbitLimits.Suffix.AnyCut.Forest.Physical.choices] at a
  have e {l : ℕ} (q : g ∈ Reentry.Uniform2754.HighSource.templates (span j) l) :
      ∀ z ∈ g, j+1+z.1 ≤ 45 := by
    rw [Reentry.Uniform2754.HighSource.templates,List.mem_toFinset] at q
    intro z hz
    have := (lt_min_iff.mp (routeAge q z hz)).1
    unfold span at this
    omega
  split at a
  · exact e a
  obtain ⟨_,_,w⟩ := mem_biUnion.mp a
  exact e w

theorem markerFee (k : Fin 3) (r : Ticket) (z : Tile)
    (lo : 11 ≤ j+1+z.1) (hi : j+1+z.1 ≤ 46) :
    probability (Reentry.Uniform2754.HighSource.occupied k r j z) ≤ 1/2048 := by
  let P := Reentry.Uniform2754.HighSource.occupied k r j z
  by_cases a : ∃ x, P x
  · obtain ⟨x,hx⟩ := a
    have free : Exposed k 0 (fun _ => True) := fun _ _ _ _ _ _ => trivial
    have q := pointAfter free (Nat.zero_le _) hi ((Event.path k x).site (j+1+z.1))
    refine (probMono (Q:=fun y => True ∧ (Event.path k y).site (j+1+z.1) =
      (Event.path k x).site (j+1+z.1)) fun y hy =>
      ⟨trivial,FrameOf.siteUnique (show (firstFrame k r j).atSite z.1 _ _ from hy) hx⟩).trans (q.trans_eq ?_)
    norm_num [probability,Masks.ind,avgConst,min_eq_left lo]
  have e : ∀ x, ¬ Reentry.Uniform2754.HighSource.occupied k r j z x := not_exists.mp a
  simp [probability,Masks.ind,e,avgConst]

theorem markerMass {m : Fin 9} (a : g ∈ filtered k n j m) (lo : 32 ≤ j) (r : Ticket) :
    probability (markers k r j g) ≤ (1/2048:ℚ)^g.length := by
  let P := fun i : Fin g.length => Reentry.Uniform2754.HighSource.occupied k r j (g.get i)
  change probability (Reentry.Uniform2754.HighSource.history P) ≤ _
  rw [historyProb]
  apply le_trans (b:=∏ _ : Fin g.length, (1/2048:ℚ))
  · apply prod_le_prod (fun _ _ => probNN _)
    intro i _
    have := inTime a _ (List.get_mem g i)
    exact markerFee (j:=j) k r (g.get i) (by omega) (by omega)
  simp
#print axioms markerMass
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
