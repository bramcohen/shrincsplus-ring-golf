import Uniform2754OrdinaryHistoryBranch
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000


inductive Probe where
  | early (i : ℕ) (b : Bool)
  | later (i : ℕ) (ys : List Bool)
  | last (i : Fin 4)
  | cover (z : ℤ)

def solo (k : Fin 3) (a : Ticket) := Event.tapes k (fun _ : Unit => a)
def directBit (k : Fin 3) (r a : Ticket) (i : ℕ) :=
  Direct (solo k a) (Event.path k r) (fun _ => Event.digits a) (Event.digits r) i

def probe (k : Fin 3) (j : ℕ) (r a : Ticket) : Probe → Prop
  | .early i b => i ≤ j ∧ (directBit k r a i ∨
    Pair ((Event.path k a).site (i+1)) (step (Sibling (Event.path k r) i) b))
  | .later i ys => j ≤ i ∧ i < 44 ∧ ys.length=45-i ∧
    (directBit k r a i ∨ branchHit (solo k a) () ys (i+1) (Sibling (Event.path k r) i))
  | .last i => Masks.supplies (Event.terminal k a) (Event.terminal k r) i
  | .cover z => (firstFrame k r j).blocked (solo k a) (j+1) (min 11 (45-j)) z

def collect {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket) (a : Bucket n) (x : Probe) :=
  ∃ h,probe k j r (a h) x

variable {n : ℕ} (k : Fin 3) (j : ℕ) (r : Ticket) (a : Bucket n)
theorem directSome (i : ℕ) : (∃ h,directBit k r (a h) i) ↔
    Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) i := by
  constructor
  · rintro ⟨h,⟨_,e⟩|⟨_,e,g⟩⟩
    · exact Or.inl ⟨h,e⟩
    exact Or.inr ⟨h,e,g⟩
  rintro (⟨h,e⟩|⟨h,e,g⟩)
  · exact ⟨h,Or.inl ⟨(),e⟩⟩
  exact ⟨h,Or.inr ⟨(),e,g⟩⟩

theorem branchSolo (h : Fin n) (ys : List Bool) (t : ℕ) (x : Site) :
    branchHit (solo k (a h)) () ys t x ↔ branchHit (Event.tapes k a) h ys t x := by
  induction ys generalizing t x with
  | nil => simp [branchHit]
  | cons b ys ih => rw [branchHit,branchHit,ih];rfl

theorem earlySome {i : ℕ} (hi : i ≤ j) :
    (∀ b,collect k j r a (.early i b)) ↔
    Direct (Event.tapes k a) (Event.path k r) (Event.digits ∘ a) (Event.digits r) i ∨
    Immediate (Event.tapes k a) (Event.path k r) i := by
  rw [←directSome]
  constructor
  · intro e
    by_cases d : ∃ h,directBit k r (a h) i
    · exact Or.inl d
    right
    intro b
    obtain ⟨h,_,g⟩ := e b
    exact ⟨h,g.resolve_left (fun f => d ⟨h,f⟩)⟩
  rintro (⟨h,e⟩|e) b
  · exact ⟨h,hi,Or.inl e⟩
  obtain ⟨h,g⟩ := e b
  exact ⟨h,hi,Or.inr g⟩

theorem laterSome {i : ℕ} (lo : j ≤ i) (hi : i<44) :
    (∀ ys : List Bool,ys.length=45-i → collect k j r a (.later i ys)) ↔ Event.valid k a r i := by
  constructor
  · intro e
    by_cases d : ∃ h,directBit k r (a h) i
    · exact prefixPass _ _ _ _ hi (Or.inl ((directSome k r a i).mp d))
    left
    rw [show 45-i=44-i+1 by omega,branchAll]
    intro ys he
    obtain ⟨h,_,_,_,g⟩ := e ys (by omega)
    exact ⟨h,(branchSolo k a h ys _ _).mp (g.resolve_left (fun f => d ⟨h,f⟩))⟩
  rintro (e|⟨h,f,g⟩) ys he
  · rw [show 45-i=44-i+1 by omega,branchAll] at e
    obtain ⟨h,g⟩ := e ys (by omega)
    exact ⟨h,lo,hi,he,Or.inr ((branchSolo k a h ys _ _).mpr g)⟩
  exact ⟨h,lo,hi,he,Or.inl (Or.inr ⟨(),f,g⟩)⟩

theorem allBlocked : (∀ z,0 ≤ z → z < size (min 11 (45-j)) →
    collect k j r a (.cover z)) ↔ completeAt k a r j (min 11 (45-j)) := by
  constructor
  · intro b z l t
    obtain ⟨h,i,e,x,_,g,u⟩ := b z l t
    exact ⟨i,e,x,h,g,u⟩
  intro b z l t
  obtain ⟨i,e,x,h,g,u⟩ := b z l t
  exact ⟨h,i,e,x,(),g,u⟩

#print axioms earlySome
#print axioms laterSome
#print axioms allBlocked
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
