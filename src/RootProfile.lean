import Trace
import Entry
namespace Placement.Trace
variable {U n r : ℕ} {T : Type} [Fintype T]

def rootLanding (x : Fin U × Fin n) : Fin 2049 :=
  ⟨pos 0 11 (x.1.val*n+x.2.val), Nat.mod_lt _ (by decide)⟩

theorem rootInj (cfg : (U=16 ∧ n=128) ∨ (U=32 ∧ n=64)) :
    Function.Injective (rootLanding (U:=U) (n:=n)) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ e
  have h := congrArg Fin.val e
  simp only [rootLanding,pos,Nat.mul_zero,zero_add] at h
  obtain ⟨ha,hb⟩ := Placement.distinct U n a.val c.val b.val d.val cfg
    a.isLt c.isLt b.isLt d.isLt h
  exact Prod.ext (Fin.ext ha) (Fin.ext hb)

theorem rootProfile (cfg : (U=16 ∧ n=128 ∧ r=34) ∨ (U=32 ∧ n=64 ∧ r=35))
    (S : Finset (Tape U n r T)) (P : Finset (Fin 2049 × Fin 4))
    (incl : ∀ c ∈ S, profileKey rootLanding c ∈ P) :
    S.card * 8192 ≤ P.card * Fintype.card (Tape U n r T) := by
  apply profileCap rootLanding cfg (rootInj _) S P incl
  exact cfg.imp (fun h => ⟨h.1,h.2.1⟩) (fun h => ⟨h.1,h.2.1⟩)
#print axioms rootProfile
end Placement.Trace
