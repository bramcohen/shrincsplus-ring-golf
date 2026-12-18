import Alias29ColumnOpponent
namespace Short2755.Primary.RootGame.Alias29.External.Projection
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
open Counter92 (Salt)
open _root_.Alias29.Digest (Answer)
open _root_.Alias29.Images ShrincsGolf
open scoped ENNReal Classical
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 8000
set_option exponentiation.threshold 10000
abbrev Record := Core Salt Message Answer
abbrev Cache := Salt × Message → Option (Option Answer)
def Tagged (t : List (Salt × Message × Answer)) (c : Cache) :=
  ∀ p g, c p = some (some g) → (p.1,p.2,g) ∈ t
structure Known (c : Record) : Prop where
  tags : Tagged c.tag3 c.cache
  seen : ∀ m x g k, c.mst m = .earlyHit x g k → (x,m,g) ∈ c.early

theorem initKnown : Known emptyCore := by
  constructor
  · intro p g h
    cases h
  · intro m x g k h
    cases h

theorem Tagged.no {t : List (Salt × Message × Answer)} {c : Cache}
    (h : Tagged t c) (p : Salt × Message) : Tagged t (Function.update c p (some none)) := by
  intro q g e
  by_cases eq : q = p
  · simp [eq] at e
  rw [Function.update_of_ne eq] at e
  exact h q g e

theorem walk_tags (d : Dig) (m : Message) (r : Salt) (n i : Nat) {t} {c : Cache}
    (hc : Tagged t c) : ∀ w ∈ support (walk d m r n i c), Tagged t w.2 := by
  induction n generalizing i c with
  | zero => simpa only [walk,support_pure,Set.mem_singleton_iff,forall_eq] using hc
  | succ n ih =>
    intro w hw
    rw [walk] at hw
    split at hw
    · exact ih _ hc w hw
    · rw [mem_support_bind_iff] at hw
      obtain ⟨b,_,hm⟩ := hw
      cases b with
      | true =>
        simp only [ite_true,support_pure,Set.mem_singleton_iff] at hm
        subst w
        exact hc
      | false =>
        simp only [Bool.false_eq_true,if_false] at hm
        exact ih _ (hc.no _) w hm

variable {c : Record}
theorem Known.set (h : Known c) (m : Message) (a : MState Salt Answer)
    (hn : ∀ x g k, a ≠ .earlyHit x g k) :
    ∀ y r b j, Function.update c.mst m a y = .earlyHit r b j → (r,y,b) ∈ c.early := by
  intro y r b j e
  by_cases ne : y = m
  · rw [ne,Function.update_self] at e
    exact (hn _ _ _ e).elim
  rw [Function.update_of_ne ne] at e
  exact h.seen y r b j e

theorem Known.touched (h : Known c) (d : Dig) (m : Message) :
    ∀ y ∈ support (touch d m c), Known y := by
  intro y hy
  unfold touch at hy
  split at hy
  · rw [mem_support_bind_iff] at hy
    obtain ⟨r,_,hr⟩ := hy
    rw [mem_support_bind_iff] at hr
    obtain ⟨w,hw,hp⟩ := hr
    simp only [support_pure,Set.mem_singleton_iff] at hp
    subst y
    refine ⟨walk_tags d m r _ _ h.tags _ hw,h.set m _ ?_⟩
    intro x g k
    cases w.1 <;> simp
  · simp only [support_pure,Set.mem_singleton_iff] at hy
    exact hy.symm ▸ h
#print axioms Known.touched
end
end Short2755.Primary.RootGame.Alias29.External.Projection
