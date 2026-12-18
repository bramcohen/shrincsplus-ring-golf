import Alias29ContactsKeys
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
open Finset Contacts Contacts.Masks PhysicalRanks
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000

/-- The four first-turn profiles on sites 512,513 can be permuted onto
the four profiles on −513,−512. The fourth profile supplies no atom. -/
private theorem sameAtoms (w z : GuardWord) (u v b : Bool) (i : Fin 4) :
    let t : End := ⟨0,u,v,z⟩
    (supplies ⟨512,false,b,w⟩ t i ↔ supplies ⟨1536,true,b,w⟩ t i) ∧
    (supplies ⟨512,true,b,w⟩ t i ↔ supplies ⟨1537,false,b,w⟩ t i) ∧
    (supplies ⟨513,false,b,w⟩ t i ↔ supplies ⟨1537,true,b,w⟩ t i) ∧
    (supplies ⟨513,true,b,w⟩ t i ↔ supplies ⟨1536,false,b,w⟩ t i) := by
  fin_cases i <;> cases u <;> cases v <;> cases b <;>
    simp +decide [supplies,GuardS,GuardT,GuardR,GuardX,Pair,End.mid,End.opp,End.leaf,End.sib]

def quiet (x : Site) (t : Column) (m : Mask) (s : Site) (c : Column) : ℚ :=
  silent (realize s c) (realize x t) m

theorem pairs (x : Site) (t : Column) (m : Mask) (b : Bool) (r : Rank) :
    let v := fun (s : Site) (u : Bool) => quiet x t m (x+s) (u,b,r)
    v 512 false = v 1536 true ∧ v 512 true = v 1537 false ∧
      v 513 false = v 1537 true ∧ v 513 true = v 1536 false := by
  have h (s : Site) (u : Bool) :
      quiet x t m (x+s) (u,b,r) = ind (avoids (realize s (u,b,r)) (realize 0 t) m) := by
    rw [quiet,silentEq]
    exact congrArg ind (propext (avoidsAdd x (realize s (u,b,r)) t m))
  have eq (s d : Site) (u v : Bool)
      (e : ∀ i, supplies (realize s (u,b,r)) (realize 0 t) i ↔
                  supplies (realize d (v,b,r)) (realize 0 t) i) :
      quiet x t m (x+s) (u,b,r) = quiet x t m (x+d) (v,b,r) := by
    rw [h,h]
    simp only [avoids,e]
  have E := sameAtoms (word r.1) (word t.2.2.1) t.1 t.2.1 b
  exact ⟨eq _ _ _ _ (fun i => (E i).1),eq _ _ _ _ (fun i => (E i).2.1),
    eq _ _ _ _ (fun i => (E i).2.2.1),eq _ _ _ _ (fun i => (E i).2.2.2)⟩

def quietSum (x : Site) (t : Column) (m : Mask) (s : Site) :=
  ∑ c : Column, quiet x t m s c

theorem balanced (x : Site) (t : Column) (m : Mask) :
    quietSum x t m (x+512) + quietSum x t m (x+513) =
    quietSum x t m (x+1536) + quietSum x t m (x+1537) := by
  unfold quietSum
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,←sum_add_distrib]
  apply sum_congr rfl
  intro r _
  obtain ⟨a,b,c,d⟩ := pairs x t m false r
  obtain ⟨e,f,g,h⟩ := pairs x t m true r
  dsimp only at a b c d e f g h
  rw [a,b,c,d,e,f,g,h]
  ring

#print axioms balanced
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.DestinationGuard
