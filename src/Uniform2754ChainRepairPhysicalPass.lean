import Uniform2754ChainRepairPhysicalQuiet
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical
open Paths
variable {j t d h : ℕ} {b : Bucket n} {y : Ticket}
variable {xs : List (Cover.Mark (Fin n))}

def prior (k : Fin 3) (y : Ticket) (t : ℕ) (a : Bucket d) :=
  Direct (Event.tapes k a) (Event.path k y) (Event.digits ∘ a) (Event.digits y) t ∨
  Immediate (Event.tapes k a) (Event.path k y) t

theorem residual (e : realization k y j h b xs) (hh : h≤11)
    (first : First (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) j)
    (f : Fin d → Fin n) (surj : ∀ u,u∉owners xs → ∃ l,f l=u)
    (before : t < j) (lag : j+xs.length≤t+10) :
    prior k y t (b ∘ f) := by
  have prev := first.2.2.2 t before
  have earlier (u : Fin n)
      (pair : Pair ((Event.path k (b u)).site t) (Sibling (Event.path k y) t)) :
      ∃ l,f l=u :=
    surj u fun hu => (rosterQuiet e hh before lag hu).1 pair
  simp only [prior,Direct,Visited,GoodSend,Immediate,Event.tapes,Function.comp_apply] at prev ⊢
  rcases prev with (⟨u,p⟩|⟨u,p,q⟩)|m
  · rw [Path.follows] at p
    obtain ⟨l,a⟩ := earlier u
      (by unfold Pair;cases r : (Event.path k (b u)).dir t <;> rw [r] at p <;> simp [←p])
    exact Or.inl (Or.inl ⟨l,by rw [a,Path.follows];exact p⟩)
  · have pair : Pair ((Event.path k (b u)).site t) (Sibling (Event.path k y) t) := by
      unfold Pair
      cases r : !(Event.turn (b u) t) <;> rw [r] at p <;> simp [←p]
    obtain ⟨l,a⟩ := earlier u pair
    exact Or.inl (Or.inr ⟨l,by rw [a];exact p,by rw [a];exact q⟩)
  right
  intro c
  obtain ⟨u,p⟩ := m c
  obtain ⟨l,a⟩ := surj u fun hu => (rosterQuiet e hh before lag hu).2 c p
  exact ⟨l,by rw [a];exact p⟩

theorem residualFirst (e : realization k y j h b xs) (hh : h≤11)
    (first : First (Event.tapes k b) (Event.path k y) (Event.digits ∘ b) (Event.digits y) j)
    (f : Fin d → Fin n) (surj : ∀ u,u∉owners xs → ∃ l,f l=u)
    (short : j+xs.length≤10) :
    First (Event.tapes k (b ∘ f)) (Event.path k y)
      (Event.digits ∘ (b ∘ f)) (Event.digits y) j := by
  refine ⟨first.1,?_,?_,fun t m => residual e hh first f surj m (by omega)⟩
  · apply mt _ first.2.1
    rintro (⟨l,p⟩|⟨l,p,q⟩)
    · exact Or.inl ⟨f l,p⟩
    exact Or.inr ⟨f l,p,q⟩
  apply mt _ first.2.2.1
  intro main c
  obtain ⟨l,p⟩ := main c
  exact ⟨f l,p⟩

end Forest.Physical
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}


namespace Forest.Physical
open Paths

variable {m : ℕ}

def index (h : m≤n) (i : Fin (n-m)) : Fin n := ⟨m+i.val,by omega⟩
def splice (h : m≤n) (X : Bucket m) (Y : Bucket (n-m)) : Bucket n :=
  fun i => if u : i.val < m then X ⟨i.val,u⟩ else Y ⟨i.val-m,by omega⟩

theorem first (h : m≤n) (X : Bucket m) (Y : Bucket (n-m)) (i : Fin m) :
    splice h X Y (Fin.castLE h i)=X i := by simp [splice]
theorem last (h : m≤n) (X : Bucket m) (Y : Bucket (n-m)) (i : Fin (n-m)) :
    splice h X Y (index h i)=Y i := by simp [splice,index]

def split (h : m≤n) : Bucket n ≃ Bucket m × Bucket (n-m) where
  toFun b := (b ∘ Fin.castLE h,b ∘ index h)
  invFun b := splice h b.1 b.2
  left_inv b := by
    funext i
    by_cases u : i.val < m
    · simp [splice,u]
    simp only [splice,dif_neg u,Function.comp_apply]
    exact congrArg b (Fin.ext (show m+(i.val-m)=i.val by omega))
  right_inv b := Prod.ext (funext (first h b.1 b.2)) (funext (last h b.1 b.2))


theorem double (h : m≤n) (P : Bucket n → Prop) :
    probability P = avg (fun X => probability (fun Y => P (splice h X Y))) := by
  unfold probability
  rw [avgCongr (split h),avgProd]
  rfl

def restPrefix (k : Fin 3) (y : Ticket) (n j m : ℕ) (Y : Bucket (n-m)) :=
  ∀ t,t < j → j+m≤t+10 → prior k y t Y

variable {g : List Tile}
def fits (g : List Tile) : Prop :=
  ∀ u ∈ g,u.1+2 ≤ g.length ∧ 0 ≤ u.2 ∧ u.2≤ size u.1

theorem fitRoute {b : Bucket n} {y : Ticket} {j H : ℕ}
    {xs : List (Cover.Mark (Fin n))} (e : realization k y j H b xs) (hh : H≤11) :
    fits (xs.map Cover.forget) := by
  intro u hu
  obtain ⟨v,m,rfl⟩ := List.mem_map.mp hu
  obtain ⟨_,l,p,_⟩ := (Cover.Band.Trail.after _ e _ m).1
  rw [List.length_map]
  exact ⟨Cover.levels e hh _ m,l,p⟩

end Forest.Physical
end
noncomputable section
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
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
end Forest.Physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
