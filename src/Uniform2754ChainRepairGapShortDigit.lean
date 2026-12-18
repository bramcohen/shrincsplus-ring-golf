import Uniform2754ChainRepairGapShortMenu
import Uniform2754ChainRepairGapWord
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
open Contacts Paths Finset Batch
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {k : Fin 3} {n c : ℕ} {z : Core k} {x : Fin n → Core k} {q : Fin n → Choice}
def hitAt (b : Fin 11) (q : Fin n → Choice) (y : Row (Fin n) b) (i : Fin 4) :=
  ∃ j,vec b.val y.2 i < ((q j).run.atSlot i.val).bid (cap b.val) (vec b.val (y.1 j) i)

def ShortMask (b : Fin 11) (c : ℕ) (m : Mask) (q : Fin n → Choice) (y : Row (Fin n) b) :=
  ∀ i : Fin 4,i.val ≤ c → (hitAt b q y i ↔ i.val<c ∧ i∉m)

theorem shortDigit (b : Fin 11) (hc : c<4) (m : ∀ j,Short b.val c z (x j) (q j))
    (y : Row (Fin n) b) (r s : Ranks (Fin n)) (i : Fin 4) (t : i.val ≤ c) :
    covered (routeOf k z) (routeOf k ∘ x) (clamp (b.val+1) (put b y r) s) (4*b.val+i.val) ↔
    hitAt b q y i := by
  let d : Fin n → Fin (radix b.val) → Draw := fun j a => ⟨routeOf k (x j),digitAt b.val a⟩
  have u (j : Fin n) :
      offer d (routeOf k z) (4*b.val) (fun _ => cap b.val) j (y.1 j) i =
        ((q j).run.atSlot i.val).bid (cap b.val) (vec b.val (y.1 j) i) := by
    rw [offered,←shortSlot (m j) hc _ t]
    rfl
  have h := Paths.bounded b.val y.2 (4*b.val+i.val)
  simp only [covered,Direct,GoodSend,stripDigits,ordinaryAt _ _ b
    (show (4*b.val+i.val)/4=b.val by omega),clamp,put,Nat.lt_succ_self,if_true,Function.update_self,
    hitAt,←u]
  simp only [offer,d,vec,Visited,paths,Function.comp_apply]
  constructor
  · rintro (⟨j,w⟩|⟨j,w,e⟩)
    · exact ⟨j,by rw [if_pos w];omega⟩
    exact ⟨j,by split <;> omega⟩
  rintro ⟨j,e⟩
  split at e
  · exact Or.inl ⟨j,by assumption⟩
  split at e
  · exact Or.inr ⟨j,by assumption,by omega⟩
  omega
#print axioms shortDigit
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest
