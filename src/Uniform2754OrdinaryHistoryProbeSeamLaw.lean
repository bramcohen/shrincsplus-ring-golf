import Uniform2754OrdinaryHistoryProbeSeamFee
import Uniform2754OrdinaryHistoryDrawRate
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Finset Contacts Cover Batch Paths
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 14000

namespace Seam
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.History2754.Witness.Repeated
open PhysicalRanks Paired

structure Law {X : Type} (p : X → Path) (w : Path) (U : Finset X) (A : Bool → ℚ) : Prop where
  base : Input p w U .pending A
  mass : (U.card:ℚ) ≤ A false
  point : ∀ n ≤ 8,∀ y : Site,n=8 ∨ frontier w n y →
    ∀ T ⊆ U,T.Nonempty → (∀ a ∈ T,(p a).site (36+n)=y) →
      Reentry.Sparse p blank T (36+n) (A true)

section
variable {X : Type} {p : X → Path} {w : Path} {U : Finset X} {i j : ℕ}
  {D : Finset ℤ} {M : ℚ}

theorem feeLaw (h : Full2754.InteriorClub p w U i j M) (lo : 26 ≤ i)
    (a : reach p w U i j D) : Law p w U (fee i j D M) := by
  refine ⟨feeInput h lo a,?_, fun _ small _ front _ sub live pin => reachedPin h a small front sub live pin⟩
  apply h.total
  intro v hv
  obtain ⟨x,hx,_,m⟩ := a v hv
  exact ⟨x,hx,locate m.2.2⟩

theorem chainLaw (h : Full2754.InteriorClub p w U i j M) (lo : 28 ≤ i) (hi : i < 32)
    (a : reach p w U i j D) (o : Option Wide.Ticket)
    (hit : ∀ t,o=some t → ∀ x ∈ U,t.keeps 32 (p x) w) :
    Law p w U (chain i j D M o) := by
  cases o with
  | none => exact feeLaw h (by omega) a
  | some t =>
    have b := hit t rfl
    apply feeLaw _ (by omega) (Reentry.Partial.Flex.Wide.History2754.Witness.Repeated.reaches b)
    apply fromClub
    simp only [fee,if_true]
    by_cases nz : 0 ∈ D
    · rw [if_pos nz]
      exact h.cross (J:=8) (n:=t.n) (by omega) (by omega) t.small (Subset.refl _) b
    rw [if_neg nz]
    exact (positive h a nz).cross (J:=8) (n:=t.n) (by omega) (by omega) t.small (Subset.refl _) b


end

variable {X : Type} {p : X → Path} {w : Path} {Z L : Finset X}
  {u j n : ℕ} {key : X → Fin u} {v : Status} {N : ℚ} {d : Fin 4} {far : Bool}

theorem lawReach (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w Z 7 N v) (sub : L ⊆ Z) (small : j ≤ 8)
    {D : Finset ℤ} (group : reach p w L (28+d.val) j D)
    (o : Option Wide.Ticket) (hit : ∀ t,o=some t → ∀ a ∈ L,t.keeps 32 (p a) w) :
    Law p w L (fun y =>
      N * chain (28+d.val) j D (startCost u 7 (28+d.val) j v) o y) := by
  rw [←scaleChain]
  let i := 28+d.val
  have lo : 4*7 ≤ i := by unfold i;omega
  have hi : i < 36 := by unfold i;omega
  have low := (Nat.cast_nonneg _).trans (Paired.totalHistory hu hw old)
  have nn : 0 ≤ N*startCost u 7 i j v :=
    mul_nonneg low ((⟨d,j,0,small⟩:Wide.Ticket).nonneg u 7 v)
  refine chainLaw ?_ (by omega) (by omega) group o hit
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

theorem lawRoot (hu : Width u) (hw : (w.site 0).val < u)
    (old : Paired.History p key w Z 7 N v) (sub : L ⊆ Z)
    (group : ∀ a ∈ L,markAt (p a) w (28+d.val) 0 0)
    (o : Option Wide.Ticket) (hit : ∀ t,o=some t → ∀ a ∈ L,t.keeps 32 (p a) w) :
    Law p w L (fun y => N * rootRate u v d o y) :=
  lawReach (d:=d) (j:=0) (D:={0}) hu hw old sub (by decide)
    (fun a ha => ⟨0,mem_singleton_self _,by decide,group a ha⟩) o hit


#print axioms lawReach
#print axioms lawRoot
end Seam
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
