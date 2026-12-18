import Uniform2754ChainRepairPhysicalBlock
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
variable {H : Type} [DecidableEq H] {V A : Finset H} {t : H → Ticket}
variable {s q z : ℕ} {w : Contacts.Path}
variable {d : Fin 4} {j r g : ℕ} {a : H → Contacts.Path}
abbrev Atlas (H : Type) := List (List (Record H))
abbrev Choose (H : Type) := ℕ → Atlas H → Menu

def possible [Fintype H] (p : Choose H) (r q z : ℕ) (a : H → Contacts.Path) (w : Contacts.Path)
    (R : Ranks H) : List ℕ → Atlas H → Prop
  | [],[] => True
  | b::bs,x::xs => plan (p b xs) r q z b a w (missing a w R b) (busy a w b) x ∧
      possible p r q z a w R bs xs
  | _,_ => False

def atlasPrice (a : H → Contacts.Path) (w : Contacts.Path) (R : Ranks H) : List ℕ → Atlas H → ℚ
  | [],[] => 1
  | b::bs,x::xs => chargeList b (missing a w R b) x * atlasPrice a w R bs xs
  | _,_ => 0

variable [Fintype H] {R : Ranks H}

theorem reverse (p : Choose H) (r : ℕ) (bs : List ℕ)
    (hq : Fintype.card H ≤ q) (v : Wave.valid q z)
    (small : ∀ b∈bs,b+4≤36)
    (e : ∀ b∈bs,∀ d : Fin 4, Joined (paths a) (45-(b+d.val)) (b+d.val+1) (Sibling w (b+d.val)) ∨
      covered w a R (b+d.val)) :
    Pays (possible p r q z a w R bs) (atlasPrice a w R bs) := by
  induction bs with
  | nil => exact single [] (by simp [possible]) (by simp [atlasPrice])
  | cons b bs ih =>
    have next := ih (fun u hu => small u (List.mem_cons_of_mem _ hu))
      (fun u hu => e u (List.mem_cons_of_mem _ hu))
    have prev (xs : Atlas H) (_ : possible p r q z a w R bs xs) :=
      block (p b xs) r (small b List.mem_cons_self) hq v (e b List.mem_cons_self)
    refine combine next prev (fun xs x => x::xs) ?_ ?_
    · rintro ⟨i,x⟩ ⟨j,y⟩ eq
      simp at eq
      rcases eq with ⟨rfl,rfl⟩
      rfl
    exact fun xs x m u => ⟨by rw [possible];exact ⟨u,m⟩,by rw [atlasPrice,mul_comm]⟩
#print axioms reverse
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.Repair.Hybrid
