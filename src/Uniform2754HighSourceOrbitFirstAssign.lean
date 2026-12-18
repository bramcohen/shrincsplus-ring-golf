import Uniform2754HighSourceOrbitFirstExpand
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 20000
variable {n t h : ℕ} {f : FrameOf} {p : Tapes (Fin n)} {g : ℤ}
def restricted (f : FrameOf) (p : Tapes (Fin n)) (t : ℕ) (g : ℤ) (T : Finset (Fin n))
    (s : Finset Spot) :=
  ∃ a : ↥s ↪ Fin n, ∀ z, a z ∈ T ∧ Many.marker f p t g z.val.1 z.val.2 (a z)

theorem fromAll {s : Finset Spot} (e : licensed f p t g s) :
    restricted f p t g univ s := by
  obtain ⟨a,u⟩ := e
  exact ⟨a,fun z => ⟨mem_univ _,u z⟩⟩

theorem takeOne {s : Finset Spot} {T : Finset (Fin n)} (a : Fin n)
    (e : restricted f p t g T s) :
    restricted f p t g (T.erase a) s ∨
      ∃ x∈s, Many.marker f p t g x.1 x.2 a ∧ restricted f p t g (T.erase a) (s.erase x) := by
  obtain ⟨b,w⟩ := e
  by_cases used : ∃ x,b x=a
  · obtain ⟨x,rfl⟩ := used
    let link : ↥(s.erase x.val) ↪ ↥s :=
      ⟨fun z => ⟨z.val,(mem_erase.mp z.property).2⟩,
       fun _ _ eq => Subtype.ext (congrArg (fun z : ↥s => z.val) eq)⟩
    refine Or.inr ⟨x.val,x.property,(w x).2,link.trans b,?_⟩
    intro z
    have ne : b (link z) ≠ b x := fun h =>
      (mem_erase.mp z.property).1 (congrArg Subtype.val (b.injective h))
    exact ⟨mem_erase.mpr ⟨ne,(w (link z)).1⟩,(w (link z)).2⟩
  exact Or.inl ⟨b,fun z => ⟨mem_erase.mpr ⟨fun h => used ⟨z,h⟩,(w z).1⟩,(w z).2⟩⟩

def charge (f : FrameOf) (k : Fin 3) (t : ℕ) (g : ℤ) (P : Bucket n → Prop)
    (T : Finset (Fin n)) (s : Finset Spot) :=
  probability (fun b => P b ∧ restricted f (Event.tapes k b) t g T s)

def newAsk (f : FrameOf) (k : Fin 3) (t : ℕ) (g : ℤ) (P : Bucket n → Prop)
    (a : Fin n) (x : Spot) (b : Bucket n) :=
  P b ∧ Many.marker f (Event.tapes k b) t g x.1 x.2 a

theorem consume (k : Fin 3) (P : Bucket n → Prop) (T : Finset (Fin n)) (a : Fin n) (s : Finset Spot) :
    charge f k t g P T s ≤ charge f k t g P (T.erase a) s +
      ∑ x∈s, charge f k t g (newAsk f k t g P a x) (T.erase a) (s.erase x) := by
  let Q (b : Bucket n) := P b ∧ restricted f (Event.tapes k b) t g (T.erase a) s
  let R (x : Spot) (b : Bucket n) :=
    newAsk f k t g P a x b ∧ restricted f (Event.tapes k b) t g (T.erase a) (s.erase x)
  have disj : charge f k t g P T s ≤ probability Q + probability (fun b => ∃ x∈s,R x b) := by
    unfold charge probability
    rw [←avgPlus]
    apply avgMono
    intro b
    have z : P b ∧ restricted f (Event.tapes k b) t g T s → Q b ∨ ∃ x∈s,R x b := by
      rintro ⟨p1,p2⟩
      rcases takeOne a p2 with r|⟨x,m,u,w⟩
      · exact Or.inl ⟨p1,r⟩
      exact Or.inr ⟨x,m,⟨p1,u⟩,w⟩
    unfold Masks.ind
    split_ifs <;> first | norm_num | contradiction
    rename_i hk hq hr
    exact False.elim ((z hk).elim hq hr)
  exact disj.trans (add_le_add_right (bucketUnion _ s R _ (fun _ e => e) (fun _ _ => le_rfl)) _)
#print axioms consume
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits
