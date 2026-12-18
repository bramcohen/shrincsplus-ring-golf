import Uniform2754ChainRepairOuterCover
import Uniform2754ChainRepairGapSource
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest
variable {j : ℕ} {i : Fin 63} {J : Type}
structure Stem (n : ℕ) (k : Fin 3) (j : ℕ) where
  Q : Ticket → Prop
  A : Family n
  visible : Exposed k (j+1) Q
  vis : ∀ a,Exposed k (j+1) (A a)
  coherent : ∀ x y,Q x → Q y → firstFrame k x j=firstFrame k y j

structure Roster (n : ℕ) (k : Fin 3) (j : ℕ) (i : Fin 63) (J : Type) where
  H : Finset J
  node : J → Stem n k j
  w : WindowPlan j i
  early : j < 26
  depth : w.depth ≤ 11

variable (F : Roster n k j i J)
def records : Finset (J × ℤ × Demand n) :=
  F.H.biUnion fun a => (starts i).biUnion fun y =>
    (univ.filter (F.node a).Q).biUnion fun x =>
      (choices n j i k x y).image (fun xs => (a,y,xs))

abbrev Row := ↥(records F)
def label (z : Row F) := z.val.1
def start (z : Row F) := z.val.2.1
def marks (z : Row F) := z.val.2.2

theorem record (a y xs) : (a,y,xs) ∈ records F ↔ a∈F.H ∧ y∈starts i ∧
    ∃ x,(F.node a).Q x ∧ xs∈choices n j i k x y := by
  simp only [records,mem_biUnion,mem_filter,mem_univ,true_and,mem_image,Prod.mk.injEq]
  constructor
  · rintro ⟨v,hv,w,hw,x,hx,z,hz,rfl,rfl,rfl⟩
    exact ⟨hv,hw,x,hx,hz⟩
  rintro ⟨ha,hy,x,hx,h⟩
  exact ⟨a,ha,y,hy,x,hx,xs,h,rfl,rfl,rfl⟩

theorem spec (z : Row F) : label F z∈F.H ∧ start F z∈starts i ∧
    ∃ x,(F.node (label F z)).Q x ∧ marks F z∈choices n j i k x (start F z) := (record F (label F z) (start F z) (marks F z)).mp z.property

def target (z : Row F) := (spec F z).2.2.choose
def entry (z : Row F) : Instance n j :=
  let a := F.node (label F z)
  { key:=k, sample:=target F z, length:=i, start:=start F z, listed:=marks F z,
    mult:=1,nn:=zero_le_one,
    d:={Q:=a.Q,A:=a.A,visibleQ:=a.visible,vis:=a.vis,
        pattern:=(spec F z).2.2.choose_spec.2,early:=F.early,w:=F.w,depth:=F.depth}}

theorem covered {c : ℚ} (hc : 1 ≤ c)
    (reach : ∀ x b,deepAt j k n b x → ∃ a∈F.H,(F.node a).Q x ∧ history (F.node a).A b) :
    c^(need n (j+12) F.w.depth F.w.width) * occurrenceCost (lengthEvent j i) k n ≤
    Load.unitCap k * Grouped.value univ (entry F) c := by
  apply Grouped.pieceCover univ (entry F) i k hc _ (fun _ _ => le_rfl)
  intro x b y hy h
  obtain ⟨a,m,p,q⟩ := reach x b h.1.1.1.1
  let z : Row F := ⟨(a,y,sideLists n j i k x y b),(record F ..).mpr ⟨m,hy,x,p,listed n j i k x y h⟩⟩
  exact ⟨z,mem_univ _,le_rfl,p,q,(F.node a).coherent x _ p (spec F z).2.2.choose_spec.1,
    h,follows n j i k x y h⟩
#print axioms covered
end Forest
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

