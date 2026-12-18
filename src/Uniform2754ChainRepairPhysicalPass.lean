import Uniform2754ChainRepairPhysicalSplice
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


namespace Forest.Physical
open Paths
variable {g : List Tile} {j : ℕ} {y : Ticket}
variable (h : g.length ≤ n) {X : Bucket g.length} {Y : Bucket (n-g.length)}

theorem extra (i : Fin n) (u : ¬i.val < g.length) : ∃ l,Y l = splice h X Y i := by
  exact ⟨⟨i.val-g.length,by omega⟩,by simp [splice,u]⟩

theorem recover (legal : fits g) (x : fixedRole k y j g (Fin.castLEEmb h) (splice h X Y)) :
    restPrefix k y n j g.length Y := by
  intro t ht lag
  have quietHead (i : Fin n) (v : i.val < g.length) :
      (¬ Pair ((Event.path k (splice h X Y i)).site t) (Sibling (Event.path k y) t)) ∧
      ∀ z,¬Pair ((Event.path k (splice h X Y i)).site (t+1)) (step (Sibling (Event.path k y) t) z) := by
    let d : Fin g.length := ⟨i.val,v⟩
    obtain ⟨age,l,r⟩ := legal _ (List.get_mem g d)
    have mark : Partial.markAt (Event.path k (splice h X Y i)) (Event.path k y)
        j (g.get d).1 (g.get d).2 := ⟨l,r,x.2 d⟩
    exact quiet mark ht (by omega)
  have prev := x.1.1.2.2.2 t ht
  have earlier (u : Fin n)
      (p : Pair ((Event.path k (splice h X Y u)).site t) (Sibling (Event.path k y) t)) :
      ∃ l,Y l = splice h X Y u := extra h u fun hu => (quietHead u hu).1 p
  simp only [prior,Direct,Visited,GoodSend,Immediate,Event.tapes,Function.comp_apply] at prev ⊢
  rcases prev with (⟨u,p⟩|⟨u,p,q⟩)|m
  · rw [Path.follows] at p
    obtain ⟨l,a⟩ := earlier u
      (by unfold Pair;cases r : (Event.path k (splice h X Y u)).dir t <;> rw [r] at p <;> simp [←p])
    exact Or.inl (Or.inl ⟨l,by rw [a,Path.follows];exact p⟩)
  · have pair : Pair ((Event.path k (splice h X Y u)).site t) (Sibling (Event.path k y) t) := by
      unfold Pair
      cases r : !(Event.turn (splice h X Y u) t) <;> rw [r] at p <;> simp [←p]
    obtain ⟨l,a⟩ := earlier u pair
    exact Or.inl (Or.inr ⟨l,by rw [a];exact p,by rw [a];exact q⟩)
  right
  intro c
  obtain ⟨u,p⟩ := m c
  obtain ⟨l,a⟩ := extra h (X:=X) (Y:=Y) u fun hu => (quietHead u hu).2 c p
  exact ⟨l,by rw [a];exact p⟩

def markers (k : Fin 3) (y : Ticket) (j : ℕ) (g : List Tile) (X : Bucket g.length) :=
  ∀ i,HighSource.occupied k y j (g.get i) (X i)

def continueCost (k : Fin 3) (y : Ticket) (j : ℕ) (g : List Tile)
    (h : g.length ≤ n) (X : Bucket g.length) (Y : Bucket (n-g.length)) :=
  restPrefix k y n j g.length Y ∧ markers k y j g X ∧ HighSource.sides k y j (splice h X Y)

theorem spliceDecomp (legal : fits g) :
    fixedRole k y j g (Fin.castLEEmb h) (splice h X Y) ↔ continueCost k y j g h X Y := by
  constructor
  · intro e
    refine ⟨recover h legal e,fun i => ?_,e.1⟩
    have z := e.2 i
    change HighSource.occupied k y j (g.get i) (splice h X Y (Fin.castLE h i)) at z
    rw [first] at z
    exact z
  intro e
  refine ⟨e.2.2,fun i => ?_⟩
  change HighSource.occupied k y j (g.get i) (splice h X Y (Fin.castLE h i))
  rw [first]
  exact e.2.1 i
#print axioms spliceDecomp
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

