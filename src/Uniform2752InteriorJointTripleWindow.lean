import Uniform2752InteriorJointOrdinaryOffer

/-! JointTripleWindow2752. -/
namespace Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
open Finset Bands Bands.Boundary Uniform2752InteriorBandValue Uniform2752InteriorBandTargets
open Short2755.Primary.RootGame.Alias29.Reentry
open Contacts Paths Batch InteriorFoldRecur
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 20000
noncomputable section
variable {k : Fin 3} {q : ℕ}
open Contacts.Cover Contacts.Sieve.Large
open _root_.Alias29.Digest (Ticket)
theorem shortChange (x : Desc k q) (b : Nat)
    (small : x.nearCase.val ≤ 2 ∨ 6 < x.nearCase.val)
    (forced : ∀ t i, x.compulsoryArr = some (t,i) → t.val ≤ x.date.val+2) :
    codeDay x.date.val (change x b).val ≤ x.date.val+2 := by
  unfold change
  dsimp only
  split
  · cases h : x.compulsoryArr with
    | none =>
      simp only
      split
      · unfold codeDay
        dsimp only
        split <;> omega
      · simp [codeDay]
    | some p =>
      obtain ⟨t,i⟩ := p
      have lt := forced t i h
      simp only
      split
      · unfold codeDay
        dsimp only
        split <;> omega
      · simp [codeDay]
  · simp [codeDay]
#print axioms shortChange

private theorem placedShort (a : Bucket q) (r : Ticket) (L : Placement q)
    (s : shared k a r L) (tr : ordered (thinned k a r (deepDate k a r)) ∈ triples) :
    (L.nearCase.val ≤ 2 ∨ 6 < L.nearCase.val) ∧
      ∀ t i, L.forced = some (t,i) → t.val ≤ deepDate k a r + 2 := by
  rcases s with ⟨rfl,_⟩ | ⟨x,l,hx,_,_,branches⟩
  · simp [plain]
  have all : ∀ xs ∈ triples, ∀ y ∈ xs, y.1.val ≤ 1 := by decide +kernel
  have age := all _ tr x (mem_ordered.mpr hx.1)
  rcases branches with ⟨f,first,_,t,_,rfl⟩ | ⟨_,_,t,ht,rfl⟩
  · have h : f.val ≤ x.1.val := first.1
    exact ⟨Or.inl (by change 1+f.val ≤ 2; omega),by simp [plain]⟩
  · refine ⟨Or.inr (by decide),?_⟩
    intro u i hu
    try simp only at hu
    split at hu
    · have eq : t = u := congrArg Prod.fst (Option.some.inj hu)
      subst u
      omega
    · contradiction

theorem tripleChange (lo : 4 ≤ q) (hi : q ≤ 28) (v : Bucket q → Ticket → ℕ)
    (x : Desc k q) (a : Bucket q) (r : Ticket) (b : ℕ)
    (nz : (varyingSource k q lo hi v).family.mass x a r ≠ 0)
    (tr : x.triple = true) : codeDay x.date.val (change x b).val ≤ x.date.val+2 := by
  let S := varyingSource k q lo hi v
  let D := S.family.data a r
  have ev : S.family.E a r := by
    by_contra h
    exact nz (if_neg h)
  have actual : D.mass x ≠ 0 := by
    change S.family.mass x a r ≠ 0 at nz
    rw [Family.mass,if_pos ev] at nz
    exact nz
  obtain ⟨p,_,hp⟩ := exists_ne_zero_of_sum_ne_zero actual
  have eq : fill D.base D.wit p = x := by
    by_contra h
    exact hp (if_neg h)
  subst x
  have t : ordered (thinned k a r (deepDate k a r)) ∈ triples := of_decide_eq_true tr
  have facts := placedShort a r (placement k a r) (placed ev.1) t
  exact shortChange (fill D.base D.wit p) b facts.1 facts.2

theorem liveDisplacement (lo : 4 ≤ q) (hi : q ≤ 28) (v : Bucket q → Ticket → ℕ)
    (c : Case) (b : ℕ) (s x : State)
    (live : EdgeLive (supported (varyingSource k q lo hi v).family c) b s x)
    (nz : (addr b s).change ≠ 0) :
    c.2.2+6 < 44 ∧ codeDay c.2.2 (addr b s).change ≤ c.2.2 + (if c.1 then 2 else 6) := by
  obtain ⟨t,ht,i,rfl,rfl,rfl⟩ := live
  obtain ⟨y,hy,a,r,hm⟩ := ht
  obtain ⟨member,eq⟩ := mem_filter.mp hy
  have date : c.2.2 = y.date.val := (mem_filter.mp member).2.2.1
  have tr : c.1 = y.triple := (mem_filter.mp member).2.1
  subst t
  have key : (addr i.val (enter (trace c y) i)).change = (change y i.val).val := by
    unfold addr
    rw [if_neg (by omega)]
    exact congrArg Fin.val (trace_vertex y c i.castSucc).1
  rw [key] at nz ⊢
  rw [date,tr]
  constructor
  · have := y.date.isLt; omega
  split
  · exact tripleChange lo hi v y a r i.val hm (by assumption)
  · exact (descFuture y i.val nz).2.2.2.1

#print axioms tripleChange
#print axioms liveDisplacement
end
end Short2755.Primary.RootGame.Alias29.Reentry.InteriorFold.Joint.History
