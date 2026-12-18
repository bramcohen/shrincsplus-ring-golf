import Uniform2754HighSourceOrbitProducer
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 18000

def closeTo (a w : Site) (r : ℤ) := ∃ d : ℤ,-r≤d ∧ d≤r ∧
    Geometry.same ((a.val:ℤ)-w.val) d

theorem samePoint (w : Site) : closeTo w w 0 := ⟨0,by omega,by omega,by simp [Geometry.same]⟩

theorem nearChild {a w : Site} {r : ℤ} (h : closeTo a w r) (b c : Bool) :
    closeTo (step a b) (step w c) (2*r+1) := by
  obtain ⟨d,l,u,e⟩ := h
  refine ⟨2*d+b.toNat-c.toNat,?_,?_,?_⟩
  · cases b <;> cases c <;> simp <;> omega
  · cases b <;> cases c <;> simp <;> omega
  unfold Geometry.same at *
  simp only [step]
  omega

theorem nearOther {a w z : Site} {r : ℤ} (h : closeTo z w r) (p : Pair a z) (b : Bool) :
    closeTo (step a b) w (r+1) := by
  obtain ⟨c,rfl⟩ : ∃ c,z=step a c := by
    rcases p with l|l
    · exact ⟨false,l⟩
    exact ⟨true,l⟩
  obtain ⟨d,l,u,e⟩ := h
  refine ⟨d+b.toNat-c.toNat,?_,?_,?_⟩
  · cases b <;> cases c <;> simp <;> omega
  · cases b <;> cases c <;> simp <;> omega
  unfold Geometry.same at *
  simp only [step] at *
  omega

theorem nearPath {a w : Path} {r : ℤ} {t : ℕ} (h : closeTo (a.site t) (w.site t) r)
    (d : ℕ) : closeTo (a.site (t+d)) (w.site (t+d)) ((r+1)*size d-1) := by
  induction d with
  | zero => simpa [size] using h
  | succ d ih =>
    rw [←Nat.add_assoc,Path.follows,Path.follows,size_succ,
      show (r+1)*(2*size d)-1=2*((r+1)*size d-1)+1 by ring]
    exact nearChild ih _ _

variable {a w : Path} {i j : ℕ} {x : ℤ}
theorem markedFar (m : Partial.markAt a w i j x) (small : j≤1)
    {r : ℤ} (cheap : r≤767) :
    ¬closeTo (a.site (i+1+j)) (w.site (i+1+j)) r := by
  rintro ⟨d,l,u,e⟩
  obtain ⟨l0,u0,m0⟩ := m
  obtain ⟨z,v0,v1,p⟩ := Partial.positionCone w i j
  have sm := size_mono small
  change size j ≤ 2 at sm
  change (Partial.frame w i).atSite j (a.site (i+1+j)) (1024+x) at m0
  unfold FrameOf.atSite orient Geometry.same at m0 p
  unfold Geometry.same at e
  split at m0 <;> split at p <;> first | contradiction | omega

theorem beforeDirect (m : Partial.markAt a w i j x) (small : j≤1) (early : i<8)
    {t : ℕ} (h : t < i) : ¬Pair (a.site t) (Sibling w t) := by
  intro p
  have q : closeTo (a.site (t+1)) (w.site (t+1)) 2 := by
    rw [a.follows,w.follows]
    exact nearOther (nearChild (samePoint _) _ _) p _
  have z := nearPath q (i+1+j-(t+1))
  rw [Nat.add_sub_of_le (by omega : t+1 ≤ i+1+j)] at z
  refine markedFar m small ?_ z
  have l := size_mono (by omega : i+1+j-(t+1)≤8)
  change size (i+1+j-(t+1)) ≤ 256 at l
  omega

theorem beforeImmediate (m : Partial.markAt a w i j x) (small : j≤1) (early : i<8)
    {t : ℕ} (h : t < i) (b : Bool) : ¬Pair (a.site (t+1)) (step (Sibling w t) b) := by
  intro p
  have q : closeTo (a.site (t+1+1)) (w.site (t+1+1)) 4 := by
    have w1 : closeTo (Sibling w t) (w.site (t+1)) 1 := by
      rw [Path.follows]
      exact nearChild (samePoint _) _ _
    rw [a.follows,w.follows]
    exact nearOther (nearChild w1 b _) p _
  have z := nearPath q (i+1+j-(t+1+1))
  rw [Nat.add_sub_of_le (by omega : t+1+1 ≤ i+1+j)] at z
  refine markedFar m small ?_ z
  have l := size_mono (by omega : i+1+j-(t+1+1)≤7)
  change size (i+1+j-(t+1+1)) ≤ 128 at l
  omega
#print axioms beforeDirect
#print axioms beforeImmediate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 16000

def orbitLeftover {n : ℕ} (b : Bucket n) : Bucket (n-3) := fun j => b ⟨j.val+3,by omega⟩

variable {n : ℕ} (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)
    (s : Shape) (x : Bucket 3) (b : Bucket n)



theorem embedRest (j : Fin (n-3)) :
    ∃ u,refill b x u=orbitLeftover b j :=
  ⟨⟨j.val+3,by omega⟩,by simp [refill,orbitLeftover]⟩

theorem splitRest (u : Fin n) :
    (∃ j,refill b x u=orbitLeftover b j) ∨ (∃ l,refill b x u=x l) := by
  by_cases h : u.val<3
  · exact Or.inr ⟨⟨u.val,h⟩,dif_pos h⟩
  left
  refine ⟨⟨u.val-3,by omega⟩,?_⟩
  rw [refill,dif_neg h,orbitLeftover]
  exact congrArg b (Fin.ext (by dsimp;omega))

def allMarked := ∀ j : Fin 3,Partial.markAt (Event.path k (x j)) (Event.path k y)
    i (generation s (realSeat j)) (coordinate s (realSeat j))

theorem actualMarkers (h : markerTriple s k y i x) : allMarked k i y s x := by
  intro j
  fin_cases j
  · exact ⟨le_refl _,by change (0:ℤ) ≤ size s.a;have := size_pos s.a;omega,h.1⟩
  · exact ⟨by change (0:ℤ)≤1;decide,by change (1:ℤ) ≤ size 1;decide,h.2.1⟩
  exact ⟨by change (0:ℤ) ≤ size s.b;have := size_pos s.b;omega,le_refl _,h.2.2⟩

theorem earlierPair (early : i<8) (a : allMarked k i y s x)
    {t : ℕ} (h : t < i) (u : Fin n)
    (p : Pair ((Event.path k (refill b x u)).site t) (Sibling (Event.path k y) t)) :
    ∃ j,refill b x u=orbitLeftover b j := by
  rcases splitRest x b u with q|⟨l,e⟩
  · exact q
  rw [e] at p
  have w : generation s (realSeat l)≤1 := by cases s <;> fin_cases l <;> decide
  exact False.elim (beforeDirect (a l) w early h p)

theorem firstLeft (early : i<8) (h : raw s k y i hn b x) :
    First (Event.tapes k (orbitLeftover b)) (Event.path k y)
      (Event.digits ∘ orbitLeftover b) (Event.digits y) i := by
  have a := actualMarkers k i y s x (threeHere s k y i hn b x h)
  obtain ⟨lt,nd,ni,prior⟩ := h.1.1
  simp only [Direct,Visited,GoodSend,Immediate,Event.tapes,Function.comp_apply] at nd ni prior
  refine ⟨lt,?_,?_,?_⟩
  · rintro (⟨l,p⟩|⟨l,p,q⟩) <;> obtain ⟨u,e⟩ := embedRest x b l
    · exact nd (Or.inl ⟨u,by rw [e];exact p⟩)
    exact nd (Or.inr ⟨u,by rw [e];exact p,by rw [e];exact q⟩)
  · intro w
    apply ni
    intro c
    obtain ⟨l,p⟩ := w c
    obtain ⟨u,e⟩ := embedRest x b l
    exact ⟨u,by rw [e];exact p⟩
  intro t ht
  simp only [Direct,Visited,GoodSend,Immediate,Event.tapes,Function.comp_apply]
  rcases prior t ht with (⟨u,p⟩|⟨u,p,q⟩)|m
  · rw [Path.follows] at p
    obtain ⟨l,e⟩ := earlierPair k i y s x b early a ht u
      (by unfold Pair;cases r : (Event.path k (refill b x u)).dir t <;> rw [r] at p <;> simp [←p])
    exact Or.inl (Or.inl ⟨l,by rw [←e,Path.follows];exact p⟩)
  · have pair : Pair ((Event.path k (refill b x u)).site t) (Sibling (Event.path k y) t) := by
      unfold Pair
      cases r : !(Event.turn (refill b x u) t) <;> rw [r] at p <;> simp [←p]
    obtain ⟨l,e⟩ := earlierPair k i y s x b early a ht u pair
    exact Or.inl (Or.inr ⟨l,by rw [←e];exact p,by rw [←e];exact q⟩)
  right
  intro c
  obtain ⟨u,p⟩ := m c
  rcases splitRest x b u with ⟨j,e⟩|⟨l,e⟩
  · exact ⟨j,by rw [←e];exact p⟩
  rw [e] at p
  have w : generation s (realSeat l)≤1 := by cases s <;> fin_cases l <;> decide
  exact False.elim (beforeImmediate (a l) w early ht c p)
#print axioms firstLeft
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
open Finset Contacts Batch
open _root_.Alias29.Digest (Ticket)
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000

variable {n : ℕ} (b : Bucket n)

def replaceRest (r : Bucket (n-3)) : Bucket n :=
  fun j => if h : j.val < 3 then b j else r ⟨j.val-3,by omega⟩

theorem newRest (r : Bucket (n-3)) : orbitLeftover (replaceRest b r)=r := by
  funext j
  simp [orbitLeftover,replaceRest]

theorem doubleRest (r : Bucket (n-3)) : replaceRest (replaceRest b r) (orbitLeftover b)=b := by
  funext j
  by_cases m : j.val<3
  · simp [replaceRest,m]
  simp only [replaceRest,dif_neg m,orbitLeftover]
  exact congrArg b (Fin.ext (by dsimp;omega))

def swapRest (n : ℕ) : Equiv.Perm (Bucket n × Bucket (n-3)) :=
  Function.Involutive.toPerm (fun z => (replaceRest z.1 z.2,orbitLeftover z.1))
    (fun z => Prod.ext (doubleRest z.1 z.2) (newRest z.1 z.2))

theorem restAverage (n : ℕ) (F : Bucket (n-3) → ℚ) :
    avg (fun w : Bucket n => F (orbitLeftover w))=avg F := by
  have z := sameAvg (swapRest n) (fun a => F a.2)
  change avg (fun a : Bucket n × Bucket (n-3) => F (orbitLeftover a.1)) = _ at z
  rw [avgProd,avgProd] at z
  simp only [avgConst] at z
  exact z

variable (k : Fin 3) (i : ℕ) (hn : 3≤n) (hi : i<44) (y : Ticket)
    (s : Shape) (x : Bucket 3)

def priorFirst (r : Bucket (n-3)) := First (Event.tapes k r) (Event.path k y)
    (Event.digits ∘ r) (Event.digits y) i

theorem firstOnRest (early : i<8) {cut : ℕ} {v : Bool} {z : Ticket}
    (h : 0 < detached k i hn hi y s cut x b v z) : priorFirst (n:=n) k i y (orbitLeftover b) := by
  unfold detached at h
  dsimp only at h
  split at h
  · let a := actualTicket (clock s i hi) cut (x 2) z v
    apply firstLeft k i hn y s (Function.update x 2 a) b early
    by_contra no
    simp [Masks.ind,show ¬raw s k y i hn b (Function.update x 2
        (actualTicket (clock s i hi) cut (x 2) z v)) from no] at h
  exact False.elim ((lt_irrefl 0) h)

theorem prefixAverage (early : i<8) (cut : ℕ) (v : Bool) (F : Bucket (n-3) → Ticket → ℚ)
    (nn : ∀ r z,0 ≤ F r z)
    (each : ∀ w z,0 < detached k i hn hi y s cut x w v z →
      detached k i hn hi y s cut x w v z ≤ F (orbitLeftover w) z) :
    avg (fun w => transfer k i hn hi y s cut x w v) ≤
    avg (fun r => Masks.ind (priorFirst (n:=n) k i y r)*avg (F r)) := by
  rw [←restAverage n]
  apply avgMono
  intro w
  unfold transfer
  rw [←avgMultiple]
  apply avgMono
  intro z
  by_cases h : 0 < detached k i hn hi y s cut x w v z
  · rw [show Masks.ind (priorFirst (n:=n) k i y (orbitLeftover w))=1 by
      simp [Masks.ind,firstOnRest w k i hn hi y s x early h],one_mul]
    exact each w z h
  apply (le_of_not_gt h).trans
  apply mul_nonneg _ (nn _ _)
  unfold Masks.ind
  split <;> norm_num
#print axioms prefixAverage
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.Return
