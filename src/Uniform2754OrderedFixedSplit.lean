import Uniform2754OrderedRebidMarks
import Uniform2754OrderedKeptShapes
namespace Uniform2754.PriceBridge.OrderedReserve
open Finset
open Short2755.Primary.RootGame.Alias29
open Short2755.Primary.RootGame.Alias29.Batch (Bucket)
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open OrderedViews
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open Short2755.Primary.RootGame.Alias29.Reentry
open Short2755.Primary.RootGame.Alias29.Batch



open Paired.Forest.Single Paired.Forest.Single.Prefix


open Contacts Paths Paired.Forest Paired.Forest.Single.Native Partial Paired Paired.Cut
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open Short2755.Primary.RootGame.Alias29.Reentry.Cover (Tile)

variable {n j B : ℕ} {k : Fin 3} {m : Fin 9} {S : Schedule}
    {z : Core k} {A : Fin n → Finset (Core k)} {s : Ranks (Fin n)}
    {x : Ticket} {b : Bucket n}


open Return.OrbitBill

def pinSets (j : ℕ) (z : Core k) (A : Fin n → Finset (Core k))
    (g : List Tile) (f : Fin g.length ↪ Fin n) (u : Fin n) :=
  (A u).filter fun y => ∀ i, f i=u → pinnedRole k z j (g.get i) y

def fixedSum (j B : ℕ) (z : Core k) (s : Ranks (Fin n))
    (A : Fin n → Finset (Core k)) (P : Occurrence) :=
  ∑ a ∈ Fintype.piFinset A, fixedCell j B z s P a

theorem fixed_split (hj : j < 32) (short : m.val < 8)
    (z : Core k) (s : Ranks (Fin n)) (A : Fin n → Finset (Core k)) (B : ℕ) (S : Schedule) :
    fixedSum j B z s A (uncharged S j m) ≤
    ∑ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span j) (m.val+3),
      ∑ f : Fin g.length ↪ Fin n, fixedSum j B z s (pinSets j z A g f) (uncharged S j m) := by
  let : Nonempty (Core k) := ⟨z⟩
  apply (div_le_div_iff_of_pos_right (by positivity : (0:ℚ) < Fintype.card (Fin n → Core k))).mp
  unfold fixedSum
  simp_rw [sum_div (s:=templates _ _),sum_div (s:=univ),←rebidPrice]
  let G := templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span j) (m.val+3)
  let R := fun (g : List Tile) (f : Fin g.length ↪ Fin n) =>
    rebid j B z s (pinSets j z A g f) (uncharged S j m)
  have u (g : List Tile) : (∑ f, avg fun x => probability (R g f x)) =
      avg (fun x => ∑ f, probability (R g f x)) :=
    OrderedViews.avg_sum univ (fun x f => probability (R g f x))
  change _ ≤ ∑ g ∈ G, ∑ f, avg fun x => probability (R g f x)
  simp_rw [u]
  rw [OrderedViews.avg_sum G (fun x g => ∑ f, probability (R g f x))]
  apply avgMono
  intro x
  refine bucketUnion _ G (fun g b => ∃ f, R g f x b) _ ?_ ?_
  · intro b hit
    obtain ⟨g,hg,f,marked⟩ := pins_of_rebid hj short hit
    refine ⟨g,hg,f,?_,hit.2⟩
    refine Fintype.mem_piFinset.mpr fun a => mem_filter.mpr
      ⟨Fintype.mem_piFinset.mp hit.1 a,?_⟩
    rintro i rfl
    exact (marked i).2
  intro g _
  exact bucketUnion _ univ (fun f => R g f x) _ (fun _ ⟨f,h⟩ => ⟨f,mem_univ _,h⟩)
    (fun _ _ => le_rfl)
#print axioms fixed_split
end
end Uniform2754.PriceBridge.OrderedReserve
