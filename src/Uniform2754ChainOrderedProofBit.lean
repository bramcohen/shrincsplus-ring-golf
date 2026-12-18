import Uniform2754ChainOrderedProofReuse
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

open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {j : Fin 44} {k : Fin 3} {m : Fin 9} {n : ℕ} {g : List Tile}

theorem paidBit (a : g ∈ filtered k n j.val m) (r : Ticket) (B : Bool) (i : Fin g.length) :
    let U := Reentry.Uniform2754.HighSource.occupied k r j.val (g.get i)
    probability (fun x => U x ∧ Event.turn x (j.val+1+(g.get i).1) = B) ≤
      probability U * (1/2) := by
  intro U
  have e := inTime a _ (List.get_mem g i)
  have free : Exposed k (j.val+1+(g.get i).1) U := by
    intro c hc l x b p
    unfold U Reentry.Uniform2754.HighSource.occupied
    rw [Wide.start _ _ _ _ hc (by omega)]
    exact p
  by_cases ex : ∃ y, U y
  · obtain ⟨y,h⟩ := ex
    exact bitAfter free (by omega) ((Event.path k y).site (j.val+1+(g.get i).1))
      (fun x hx => FrameOf.siteUnique (show (firstFrame k r j.val).atSite (g.get i).1 _ _ from hx) h) B
  have no := not_exists.mp ex
  simp [probability,no,Masks.ind,avgConst]

theorem paidHistory (a : g ∈ filtered k n j.val m) (size : 0 < g.length)
    (r : Ticket) (B : Bool) :
    probability (Reentry.Uniform2754.HighSource.history (reads j k r g B)) ≤
      probability (markers k r j.val g) * (1/2) := by
  let q : Fin g.length := ⟨g.length-1,by omega⟩
  have ql : q.val+1=g.length := by unfold q; simp;omega
  let H := fun i : Fin g.length => Reentry.Uniform2754.HighSource.occupied k r j.val (g.get i)
  let P := fun (i : Fin g.length) x => Event.turn x (j.val+1+(g.get i).1)=B
  have h := historyHit {q} {q} (Subset.refl _) H P (fun _ => 1/2)
      (fun i _ => paidBit a r B i)
  rw [prod_singleton] at h
  refine le_trans ?_ h
  apply probMono
  intro X e
  refine ⟨fun i => (e i).1,?_⟩
  intro i hi
  have add (Q : Fin g.length → Ticket → Prop) (v : Q i (X i)) : i ∈ liveSet {q} Q X :=
    mem_filter.mpr ⟨hi,v⟩
  exact add P ((e i).2 (by rw [mem_singleton.mp hi]; exact ql))

theorem paidReuse (h : ordered j m) (lo : 32 ≤ j.val) (hi : j.val ≤ 35)
    (a : g ∈ filtered k n j.val m) (r : Ticket) (B : Bool)
    (S : Finset (Fin g.length)) (t : Fin g.length → ℕ) (x : Fin g.length → Site)
    (time : ∀ i ∈ S, j.val+1+farAge j i.val ≤ t i ∧ t i ≤ 46) :
    probability (fun X => Reentry.Uniform2754.HighSource.history (reads j k r g B) X ∧
      ∀ i ∈ S, (Event.path k (X i)).site (t i)=x i) ≤
      probability (markers k r j.val g) * (1/2) * ∏ i ∈ S, fee j g i := by
  have hm : m.val < 8 := by unfold ordered at h;rw [if_pos hi] at h;omega
  have L := (nearSlot a hm).1
  apply le_trans (reuseFee h lo hi a _ (readsFree h lo hi a r B) S t x time)
  exact mul_le_mul_of_nonneg_right (paidHistory a (by omega) r B)
    (prod_nonneg fun i _ => by unfold fee; positivity)
#print axioms paidReuse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
