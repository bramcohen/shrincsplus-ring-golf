import Uniform2754ChainRepairGather
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000

variable {H : Type} [Fintype H] [DecidableEq H]
abbrev Sample (H : Type) := H → _root_.Alias29.Digest.Ticket
abbrev Offer (H : Type) := List (Row H)
variable {q z : ℕ} {k : Fin 3} {x : _root_.Alias29.Digest.Ticket} {b : Sample H}

def ranks (b : Sample H) (x : _root_.Alias29.Digest.Ticket) : Ranks H :=
  ⟨fun i j => (Paths.splitRanks (b j).2).1 i, (Paths.splitRanks x.2).1⟩

def direct (k : Fin 3) (b : Sample H) (x : _root_.Alias29.Digest.Ticket) (s : ℕ) :=
  busy (Event.path k ∘ b) (Event.path k x) s
def gaps (k : Fin 3) (b : Sample H) (x : _root_.Alias29.Digest.Ticket) (s : ℕ) :=
  missing (Event.path k ∘ b) (Event.path k x) (ranks b x) s
def fits (q z : ℕ) (k : Fin 3) (b : Sample H) (x : _root_.Alias29.Digest.Ticket)
    (s : ℕ) (ys : Offer H) :=
  schedule s q z (gaps k b x s) (direct k b x s) ys ∧
    ∀ xs ∈ ys, occurs s (Event.path k ∘ b) (Event.path k x) xs
def charge (q z : ℕ) (k : Fin 3) (b : Sample H) (x : _root_.Alias29.Digest.Ticket)
    (s : ℕ) :=
  factor s q z (gaps k b x s) (direct k b x s)

theorem regular (h : Event.regular k b x) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z) (s : ℕ) (hs : s+4 ≤ 36) :
    Pays (fits q z k b x s) (charge q z k b x s) := by
  apply block (a:=Event.path k ∘ b) (w:=Event.path k x) (R:=ranks b x) hs hq v
  intro d
  rcases h.1 (s+d.val) (by omega) with hit|hit
  · exact Or.inl hit
  exact Or.inr (Or.inr hit)

theorem joint (h : Event.regular k b x) (hq : Fintype.card H ≤ q)
    (v : Wave.valid q z) :
    Pays (fun ys : Offer H × Offer H => fits q z k b x 28 ys.1 ∧ fits q z k b x 32 ys.2)
      (fun ys => charge q z k b x 28 ys.1 * charge q z k b x 32 ys.2) := by
  refine combine (regular h hq v 28 (by decide))
    (t:=fun _ => fits q z k b x 32) (u:=fun _ => charge q z k b x 32)
    (fun _ _ => regular h hq v 32 (by decide)) Prod.mk ?_ ?_
  · rintro ⟨i,a⟩ ⟨j,b⟩ h
    simp at h
    rcases h with ⟨rfl,rfl⟩
    rfl
  exact fun i j p r => ⟨⟨p,r⟩,rfl⟩

#print axioms joint
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair

