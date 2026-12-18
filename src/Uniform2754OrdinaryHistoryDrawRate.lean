import Uniform2754OrdinaryHistoryDrawFee
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open Contacts Cover PhysicalRanks Finset Paired Paths Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 15000
open Full2754.Positive (stripHit stripOffsets)

def scoreHit (a w : Path) (d : Fin 4) (far : Bool) (n : ℕ) :=
  if far then ∃ j, 1 ≤ j ∧ j ≤ 8 ∧ stripHit a w (28+d.val) j n
  else ∃ j, 1 ≤ j ∧ j ≤ 8 ∧ ∃ x,markAt a w (28+d.val) j x ∧
    x < size j ∧ n = Wave.amount 512 10 j x - 2

def allowed (far : Bool) (j n : ℕ) :=
  if far then stripOffsets j n else Full2754.offsets 512 j n

def depths (far : Bool) (n : ℕ) :=
  (Icc 1 8).filter fun j => (allowed far j n).Nonempty

def scoreRate (u : ℕ) (v : Status) (d : Fin 4) (far : Bool) (n : ℕ)
    (o : Option Wide.Ticket) (y : Bool) :=
  ∑ j ∈ depths far n,chain (28+d.val) j (allowed far j n)
    (startCost u 7 (28+d.val) j v) o y

def rootRate (u : ℕ) (v : Status) (d : Fin 4) (o : Option Wide.Ticket) (y : Bool) :=
  chain (28+d.val) 0 {0} (startCost u 7 (28+d.val) 0 v) o y

variable {X : Type} {p : X → Path} {w : Path} {Z L : Finset X}
  {u j n : ℕ} {key : X → Fin u} {v : Status} {N : ℚ} {d : Fin 4} {far : Bool}

theorem reachInput (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w Z 7 N v) (sub : L ⊆ Z) (small : j ≤ 8)
    {D : Finset ℤ} (group : reach p w L (28+d.val) j D)
    (o : Option Wide.Ticket) (hit : ∀ t,o=some t → ∀ a ∈ L,t.keeps 32 (p a) w) :
    Input p w L .pending (fun y =>
      N * chain (28+d.val) j D (startCost u 7 (28+d.val) j v) o y) := by
  rw [←scaleChain]
  let i := 28+d.val
  have lo : 4*7 ≤ i := by unfold i;omega
  have hi : i < 36 := by unfold i;omega
  have low := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw old)
  have nn : 0 ≤ N*startCost u 7 i j v :=
    mul_nonneg low ((⟨d,j,0,small⟩:Wide.Ticket).nonneg u 7 v)
  refine chainInput ?_ (by omega) (by omega) group o hit
  refine ⟨hi,small,nn,?_,?_⟩
  · intro a ha
    obtain ⟨x,_,r,m⟩ := group a ha
    exact ⟨x,m.1,r,m.2.2⟩
  intro T st eq
  rcases T.eq_empty_or_nonempty with z|⟨a,ha⟩
  · intro R sr _
    have e : R=∅ := eq_empty_of_forall_notMem (fun x hx => by have := sr hx; simp [z] at this)
    rw [e,card_empty,Nat.cast_zero,zero_mul];exact nn
  have link : ready 7 (i+1+j) v ∧ startCost u 7 i j v=startPin u 7 (i+1+j) v := by
    cases v with
    | pending => exact ⟨trivial,rfl⟩
    | centered => exact ⟨by change 4*7 ≤ i+1+j;omega,rfl⟩
    | released y l r m =>
      obtain ⟨_,hy,hd,ok,k,_⟩ := old.2
      obtain ⟨x,_,t,h⟩ := group a (st ha)
      have w1 := minAgeBound (i:=i) (j:=j) (x:=x) (rev:= !w.dir i) (by omega)
        (k a (sub (st ha))) ok h
      exact ⟨by change 4*y+l+1 ≤ i+1+j;omega,if_neg (by omega)⟩
  change Sparse p blank T (i+1+j) (N * startCost u 7 i j v)
  rw [link.2]
  exact initialPin hw old (st.trans sub) link.1 (by omega)
    (y:=(p a).site (i+1+j)) (fun x hx => eq x hx a ha)

theorem rootInput (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w Z 7 N v) (sub : L ⊆ Z)
    (group : ∀ a ∈ L,markAt (p a) w (28+d.val) 0 0)
    (o : Option Wide.Ticket) (hit : ∀ t,o=some t → ∀ a ∈ L,t.keeps 32 (p a) w) :
    Input p w L .pending (fun y => N * rootRate u v d o y) :=
  reachInput (d:=d) (j:=0) (D:={0}) hu hw old sub (by decide)
    (fun a ha => ⟨0,mem_singleton_self _,by decide,group a ha⟩) o hit

#print axioms rootInput
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
