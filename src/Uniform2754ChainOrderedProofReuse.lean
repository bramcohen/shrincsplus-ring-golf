import Uniform2754ChainOrderedProofStopped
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

def farAge (j : Fin 44) (i : ℕ) := min (43-j.val) (if i=0 then 9 else 10)
def used (g : List Tile) (i : Fin g.length) := (g.get i).1 +
  if i.val+1=g.length then 1 else 0
def fee (j : Fin 44) (g : List Tile) (i : Fin g.length) : ℚ :=
  1 / 2^(farAge j i.val-used g i)

theorem ages (h : ordered j m) (lo : 32 ≤ j.val) (hi : j.val ≤ 35)
    (a : g ∈ filtered k n j.val m) (i : Fin g.length) :
    used g i ≤ farAge j i.val ∧ j.val+1+used g i ≤ 43 ∧ farAge j i.val ≤ 10 := by
  unfold ordered at h
  rw [if_pos hi] at h
  have x := (nearSlot a (by omega)).1
  have z := ((mem_filter.mp a).2.1 _ (List.get_mem g i)).1
  unfold used farAge
  split_ifs <;> omega

def reads (j : Fin 44) (k : Fin 3) (r : Ticket) (g : List Tile)
    (B : Bool) (i : Fin g.length) (x : Ticket) :=
  Reentry.Uniform2754.HighSource.occupied k r j.val (g.get i) x ∧
    (i.val+1=g.length → Event.turn x (j.val+1+(g.get i).1)=B)

theorem readsFree (h : ordered j m) (lo : 32 ≤ j.val) (hi : j.val ≤ 35)
    (a : g ∈ filtered k n j.val m) (r : Ticket) (B : Bool) (i : Fin g.length) :
    Exposed k (j.val+1+used g i) (reads j k r g B i) := by
  have u := (ages h lo hi a i).2.1
  unfold used at *
  intro c hc l x b e
  obtain ⟨p,q⟩ := e
  refine ⟨?_,?_⟩
  · unfold Reentry.Uniform2754.HighSource.occupied
    rw [Wide.start _ _ _ _ (by omega) (by omega)]
    exact p
  intro v
  rw [if_pos v] at hc
  rw [Wide.before _ _ _ (by omega) (by omega)]
  exact q v

theorem reuseFee (h : ordered j m) (lo : 32 ≤ j.val) (hi : j.val ≤ 35)
    (a : g ∈ filtered k n j.val m) (H : Fin g.length → Ticket → Prop)
    (free : ∀ i, Exposed k (j.val+1+used g i) (H i))
    (S : Finset (Fin g.length)) (t : Fin g.length → ℕ) (x : Fin g.length → Site)
    (time : ∀ i ∈ S, j.val+1+farAge j i.val ≤ t i ∧ t i ≤ 46) :
    probability (fun X => Reentry.Uniform2754.HighSource.history H X ∧
      ∀ i ∈ S, (Event.path k (X i)).site (t i)=x i) ≤
    probability (Reentry.Uniform2754.HighSource.history H) * ∏ i ∈ S, fee j g i := by
  let P := fun i y => (Event.path k y).site (t i)=x i
  refine le_trans ?_ (historyHit S S (Subset.refl _) H P (fee j g) ?_)
  · apply probMono
    intro X e
    refine ⟨e.1, ?_⟩
    intro i hi
    have add (Q : Fin g.length → Ticket → Prop) (q : Q i (X i)) : i ∈ liveSet S Q X := mem_filter.mpr ⟨hi,q⟩
    exact add P (e.2 i hi)
  intro i hS
  obtain ⟨l,u⟩ := time i hS
  obtain ⟨s,_,b⟩ := ages h lo hi a i
  apply le_trans (pointAfter (free i) (by omega) u (x i))
  apply mul_le_mul_of_nonneg_left _ (probNN _)
  unfold fee
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (by omega)
#print axioms reuseFee
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
