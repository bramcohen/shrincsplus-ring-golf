import Uniform2754OutsideTripleEdgeTrafficReach
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
open Contacts Batch Finset Uniform2754.HighSource Paths Tensor Repair Interior Function Window
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 18000

variable {n j : ℕ} {T : List ℕ} {D : Traffic n} {k : Fin 3} {r x : Ticket} {a : Bucket n}

def lost (D : Traffic n) (T : List ℕ) (i : Fin n) :=
  (D.centers i).filter (fun t => t∈T ∨ ∃ l,i<l ∧ t∈D.times l)

def losses (u : Vector11) (F : Finset ℕ) (v : Vector11) :=
  ∀ t∈F, Paths.ordinary v t < Paths.ordinary u t

def eligible (D : Traffic n) (T : List ℕ) (k : Fin 3) (r : Ticket) (a : Bucket n) :=
  D.along k r a ∧ ∀ i, losses (draw k r).2.1 (lost D T i) (draw k (a i)).2.1

def priority (D : Traffic n) (T : List ℕ) (k : Fin 3) (r : Ticket) (a : Bucket n) :=
  Masks.ind (eligible D T k r a)

theorem centerRequired {t : ℕ}
    (site : (Event.path k x).site t=(Event.path k r).site t) (no : ¬ DirectBy k t r x) :
    Event.digits x t < Event.digits r t := by
  by_contra! rank
  apply no
  by_cases p : (Event.path k x).dir t = (Event.path k r).dir t
  · exact Or.inr ⟨by rw [site,p]; rfl,rank⟩
  have d : (Event.path k x).dir t = !((Event.path k r).dir t) := by
    cases h : (Event.path k x).dir t <;> cases e : (Event.path k r).dir t <;> simp_all
  exact Or.inl (by rw [Path.follows,site,d];rfl)

theorem firstPriority (h : D.along k r a) (miss : ∀ t∈T,repair t k n a r)
    (prior : ∀ i,∀ t∈D.times i,∀ l < i,¬DirectBy k t r (a l)) :
    eligible D T k r a := by
  refine ⟨h,?_⟩
  intro i t ht
  obtain ⟨c,q⟩ := mem_filter.mp ht
  have no : ¬ DirectBy k t r (a i) := by
    rcases q with u|⟨l,o,p⟩
    · intro d
      exact (miss _ u).2 ((witnessIff k t r a).mpr ⟨i,d⟩)
    exact prior _ _ p _ o
  exact centerRequired (h.1.center i t c) no

theorem priorityCover (hj : j ≤ 27) (h : deepAt j k n a r) :
    ∃ (D : Traffic n) (T : List ℕ), T.Pairwise (· > ·) ∧ (∀ t∈T,t<j) ∧
      (∀ t∈T, repair t k n a r) ∧ D.Tight j T ∧ eligible D T k r a := by
  obtain ⟨D,T,p,q,w,e,u,f,v⟩ := Traffic.tightCover hj h
  exact ⟨D,T,p,q,w,e,firstPriority ⟨u,f⟩ w v⟩

theorem prioritySupported (D : Traffic n) (T : List ℕ) (k : Fin 3) (r : Ticket) :
    D.Supported k r (priority D T k r) where
  nn _ := indNN _
  seen a nz := by
    by_cases e : eligible D T k r a
    · exact e.1.1
    simp [priority,Masks.ind,e] at nz
  stable a i x y eq _ visits site := by
    have ranks (l) : (draw k (update a i x l)).2.1 = (draw k (update a i y l)).2.1 := by
      by_cases p : l=i
      · subst l; simp only [update_self,eq]
      rw [update_of_ne p,update_of_ne p]
    unfold priority eligible
    apply congrArg Masks.ind
    apply propext
    apply and_congr
    · exact ⟨fun h => D.preserving h eq visits site,fun h => D.preserving h eq.symm
        (fun j hj => ⟨(visits j hj).1.symm,(visits j hj).2.1.symm,(visits j hj).2.2.symm⟩)
        (fun j hj => (site j hj).symm)⟩
    exact forall_congr' fun l => by rw [ranks l]

#print axioms priorityCover
#print axioms prioritySupported
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge.Visits
