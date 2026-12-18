import Uniform2754ChainOrderedProofRank
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

variable {I J : Type} {P : I → Path} {Q : J → Path} {p : Fin 44}

structure Sim (f : FrameOf) (p : Fin 44) (P : I → Path) (Q : J → Path) : Prop where
  leaf : ∀ i, ∃ h, (P i).site 46 = (Q h).site 46
  sent : ∀ i t, p.val < t → t < 46 → inside f (t-p.val) (nextSite (P i) t) →
    ∃ h, nextSite (P i) t = nextSite (Q h) t

theorem Sim.transfer {f : FrameOf} (s : Sim f p P Q) {t d : ℕ} {y : Site}
    (a : p.val < t) (b : d+t=46) (c : inside f (t-(p.val+1)) y)
    (h : Joined (paths P) d t y) : Joined (paths Q) d t y := by
  induction d generalizing t y with
  | zero =>
    have et : t=46 := by omega
    subst t
    obtain ⟨i,e⟩ := h
    obtain ⟨j,r⟩ := s.leaf i
    exact ⟨j,r.symm.trans e⟩
  | succ d ih =>
    intro z
    have next := insideMore c z
    rw [show t-(p.val+1)+1=t-p.val by omega] at next
    rcases h z with q|⟨i,e⟩
    · exact Or.inl (ih (by omega) (by omega) (by simpa using next) q)
    change nextSite (P i) t = move y z at e
    rw [← e] at next
    obtain ⟨j,r⟩ := s.sent i t a (by omega) next
    exact Or.inr ⟨j,r.symm.trans e⟩

theorem inCone {t : ℕ} (a : p.val < t) :
    inside (firstFrame k x p.val) (t-p.val) (Sibling (Event.path k x) t) := by
  have q := cone (anchor k x p.val) (t-(p.val+1))
  rw [Nat.add_sub_of_le a] at q
  rw [show t-p.val = t-(p.val+1)+1 by omega]
  exact insideMore q _

theorem guardCopy {A : I → End} {B : J → End} {e : End}
    (copy : ∀ i, ∃ j, A i = B j) (hit : Guard A e) : Guard B e := by
  have lift (F : End → Prop) (h : ∃ i, F (A i)) : ∃ j, F (B j) := by
    obtain ⟨i,h⟩ := h
    obtain ⟨j,q⟩ := copy i
    exact ⟨j,q ▸ h⟩
  exact ⟨lift (fun a => GuardS a e) hit.1,lift (fun a => GuardT a e) hit.2.1,
    hit.2.2.imp (lift (fun a => GuardR a e)) (fun h b => lift (fun a => GuardX a e b) (h b))⟩
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks
variable {I J : Type} {P : I → Path} {Q : J → Path} {p : Fin 44} {t : ℕ}

theorem upTo (a : Path) (c : PhysicalRanks.Column) (u : t ≤ 44) :
    (completePath a c).site t = a.site t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Path.follows,Path.follows,ih (by omega)]
    exact congrArg (move (a.site t)) (if_pos (by omega : t<44))

theorem sendTo (a : Path) (c : PhysicalRanks.Column) (u : t < 44) :
    nextSite (completePath a c) t = nextSite a t := by
  rw [nextSite,nextSite,upTo _ _ u.le]
  exact congrArg (fun b => move (a.site t) (!b)) (if_pos u)

theorem sameEnding {a b : Path} (e : a.site 44 = b.site 44) (c : PhysicalRanks.Column) (lo : 44 ≤ t) :
    (completePath a c).site t = (completePath b c).site t ∧
      nextSite (completePath a c) t = nextSite (completePath b c) t := by
  have eq (r : ℕ) (h : 44 ≤ r) : (completePath a c).dir r = (completePath b c).dir r := by
    simp [completePath,if_neg (not_lt_of_ge h)]
  have s : (completePath a c).site t = (completePath b c).site t := by
    induction t,lo using Nat.le_induction with
    | base => rw [upTo _ _ le_rfl,upTo _ _ le_rfl,e]
    | succ r h ih => rw [Path.follows,Path.follows,ih,eq r h]
  exact ⟨s,by rw [nextSite,nextSite,s,eq t lo]⟩

theorem simOf {f : FrameOf} (c : I → PhysicalRanks.Column) (d : J → PhysicalRanks.Column)
    (ends : ∀ i, ∃ j, (P i).site 44 = (Q j).site 44 ∧ c i = d j)
    (hits : ∀ i t, p.val < t → t < 44 → inside f (t-p.val) (nextSite (P i) t) →
      ∃ j, nextSite (P i) t = nextSite (Q j) t) :
    Sim f p (fun i => completePath (P i) (c i)) (fun j => completePath (Q j) (d j)) := by
  constructor
  · intro i
    obtain ⟨j,e,h⟩ := ends i
    exact ⟨j,by rw [h];exact (sameEnding e _ (by decide : 44 ≤ 46)).1⟩
  intro i t a b inF
  by_cases u : t < 44
  · rw [sendTo _ _ u] at inF
    obtain ⟨j,q⟩ := hits i t a u inF
    exact ⟨j,by rw [sendTo _ _ u,sendTo _ _ u,q]⟩
  obtain ⟨j,e,h⟩ := ends i
  exact ⟨j,by rw [h];exact (sameEnding e _ (le_of_not_gt u)).2⟩
#print axioms simOf
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired
variable {I J : Type} {P : I → Path} {Q : J → Path} {p : Fin 44} {t : ℕ}

theorem plays (a : Path) (b : PhysicalRanks.Column) (u : t < 44) :
    Sibling (completePath a b) t = Sibling a t := sendTo a b u

theorem finalCopy (small : p.val < 36) (c : I → PhysicalRanks.Column) (d : J → PhysicalRanks.Column)
    (ends : ∀ i, ∃ j, (P i).site 44 = (Q j).site 44 ∧ c i = d j)
    (hits : ∀ i t, p.val < t → t < 44 → inside (firstFrame k x p.val) (t-p.val) (nextSite (P i) t) →
      ∃ j, nextSite (P i) t = nextSite (Q j) t)
    (R : Paired.Ranks I) (S : Paired.Ranks J) (target : R.2=S.2)
    (rank : ∀ i t, p.val < t → t < 44 → nextSite (P i) t = Sibling (Event.path k x) t →
      ∃ j, nextSite (Q j) t = Sibling (Event.path k x) t ∧ stripDigits R.1 i t = stripDigits S.1 j t)
    (b : PhysicalRanks.Column) (h : finalEight (Event.path k x) P R b c) :
    finalEight (Event.path k x) Q S b d := by
  have s := simOf c d ends hits
  refine ⟨?_,guardCopy ?_ h.2⟩
  · intro l
    let t := 36+l.val
    have u : t<44 := by unfold t;omega
    have a : p.val < t := by unfold t;omega
    have lift (z : Joined (paths (fun i => completePath (P i) (c i))) (45-t) (t+1)
        (Sibling (completePath (Event.path k x) b) t)) :=
      s.transfer (by omega : p.val < t+1) (by omega : 45-t+(t+1)=46)
        (show inside (firstFrame k x p.val) (t+1-(p.val+1)) (Sibling (completePath (Event.path k x) b) t) by
          rw [plays _ _ u,Nat.add_sub_add_right];exact inCone a) z
    rcases h.1 l with q|q|⟨i,e,r⟩
    · exact Or.inl (lift q)
    · exact Or.inl (lift (visitedJoined _ _ _ _ q))
    change nextSite (completePath (P i) (c i)) t = Sibling (completePath (Event.path k x) b) t at e
    rw [sendTo _ _ u,plays _ _ u] at e
    obtain ⟨j,eq,rj⟩ := rank i t a u e
    refine Or.inr (Or.inr ⟨j,?_,?_⟩)
    · change nextSite (completePath (Q j) (d j)) t = Sibling (completePath (Event.path k x) b) t
      rw [sendTo _ _ u,plays _ _ u,eq]
    change Paths.ordinary S.2 t ≤ stripDigits S.1 j t
    rw [← target,← rj]
    exact r
  intro i
  obtain ⟨j,r,q⟩ := ends i
  exact ⟨j,by rw [r,q]⟩
#print axioms finalCopy
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

open Reentry.Partial PhysicalRanks Reentry.Paired
variable {I : Type}

def columnEquiv (e : Equiv.Perm (Option I)) :
    ((I → PhysicalRanks.Column) × PhysicalRanks.Column) ≃ (Option I → PhysicalRanks.Column) where
  toFun a j := (e.symm j).elim a.2 a.1
  invFun b := (fun i => b (e (some i)),b (e none))
  left_inv a := by simp
  right_inv b := by
    funext j
    generalize eq : e.symm j = r
    have u : j=e r := by rw [←eq];simp
    cases r <;> simp [u]

def rankEquiv (e : Fin 11 → Equiv.Perm (Option I)) :
    (Paired.Ranks I × Vector11) ≃ Paired.Ranks (Option I) where
  toFun a := (fun t j => ((e t).symm j).elim (a.2 t) (a.1.1 t),a.1.2)
  invFun b := ((fun t i => b.1 t (e t (some i)),b.2),fun t => b.1 t (e t none))
  left_inv a := by simp
  right_inv b := by
    refine Prod.ext ?_ rfl
    funext t j
    change ((e t).symm j).elim (b.1 t (e t none)) (fun i => b.1 t (e t (some i))) = b.1 t j
    generalize eq : (e t).symm j = r
    have u : j=e t r := by rw [←eq];simp
    cases r <;> simp [u]

theorem rank_eq (e : Fin 11 → Equiv.Perm (Option I))
    (a : Paired.Ranks I × Vector11) (i : I) (t : ℕ) (u : t/4 < 11) :
    stripDigits a.1.1 i t =
      stripDigits (rankEquiv e a).1 (e ⟨t/4,u⟩ (some i)) t := by
  simp [stripDigits,Paths.ordinary,u,rankEquiv]

theorem avgExtra {A B : Type} [Fintype A] [Fintype B] [Nonempty B] (f : A → ℚ) :
    avg f = avg (fun a : A × B => f a.1) := by
  rw [avgProd];simp only [avgConst]
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
