import Alias29PinFlexSelect
import Alias29PinFlexPort
import Alias29PinTariff
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}

variable {u b i j J n : ℕ} {key : X → Fin u} {U V : Finset X} {v : Status} {M N : ℚ}
def startCost (u b i j : ℕ) (v : Status) :=
  match v with
  | .released a d r _ => if i+1+j < 4*a+d+1+minimumAge r then 0 else startPin u b (i+1+j) v
  | _ => startPin u b (i+1+j) v
theorem windowClub (hw : (w.site 0).val < u) (old : Paired.History p key w U b M v)
    (lo : 4*b ≤ i) (hi : i < 36) (small : j ≤ 8)
    (sub : V ⊆ U) (group : ∀ a ∈ V,inGroup (p a) w i J j n)
    (low : 0 ≤ N) (price : M*startCost u b i j v ≤ N) :
    Club p w V i j N := by
  refine ⟨hi,small,low,fun a ha => (group a ha).hit,?_⟩
  intro T st eq
  rcases T.eq_empty_or_nonempty with z|⟨a,ha⟩
  · intro R sr _
    have e : R=∅ := eq_empty_of_forall_notMem (fun x hx => by have := sr hx; simp [z] at this)
    rw [e,card_empty,Nat.cast_zero,zero_mul];exact low
  have link : ready b (i+1+j) v ∧ startCost u b i j v=startPin u b (i+1+j) v := by
    cases v with
    | pending => exact ⟨trivial,rfl⟩
    | centered => exact ⟨by change 4*b ≤ i+1+j;omega,rfl⟩
    | released y d r m =>
      obtain ⟨_,hy,hd,ok,k,_⟩ := old.2
      obtain ⟨x,l,t,e⟩ := (group a (st ha)).hit
      have h := size_pos j
      have w1 := minAgeBound (i:=i) (j:=j) (x:=x) (rev:= !w.dir i) (by omega)
        (k a (sub (st ha))) ok ⟨l,by omega,e⟩
      exact ⟨by change 4*y+d+1 ≤ i+1+j;omega,if_neg (by omega)⟩
  rw [link.2] at price
  exact sparseMono p (initialPin hw old (st.trans sub) link.1 (by omega)
    (y:=(p a).site (i+1+j)) (fun x hx => eq x hx a ha)) (Subset.refl _) price
theorem windowPort (hw : (w.site 0).val < u) (old : Paired.History p key w U b M v)
    (lo : 4*b ≤ i) (cut : 26 ≤ i) (hi : i < 36) (small : j ≤ 8)
    (sub : V ⊆ U) (group : ∀ a ∈ V,inGroup (p a) w i J j n)
    (low : 0 ≤ N) (price : M*startCost u b i j v ≤ N) :
    Port p key w V .pending (fun x => if x then reused i j N else (options J j n).card*N) :=
  .group (windowClub hw old lo hi small sub group low price) cut group
#print axioms windowPort

end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex
