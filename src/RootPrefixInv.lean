import RootPrefixTape
namespace Short2755.Primary.RootGame.Counter92
open ShrincsGolfCandidate.Bgs4.Ext2899.R97
open OracleComp OracleSpec OracleComp.EvalDist
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {G Msg D : Type} [DecidableEq G] [DecidableEq Msg]

theorem remain (P : Prm G D) (b e : List D) (q l : ℕ)
    (adv : Adv G Msg D) (s : St G Msg D) (h : Inv b e l s)
    (t : St G Msg D) (ht : t ∈ support (run P adv q l s)) :
    ∃ r, Inv b e r t ∧ l ≤ q+r := by
  induction q generalizing l adv s with
  | zero =>
    cases adv <;> simp only [run,support_pure,Set.mem_singleton_iff] at ht <;>
      subst t <;> exact ⟨l,h,by omega⟩
  | succ q ih =>
    cases adv with
    | done =>
      simp only [run,support_pure,Set.mem_singleton_iff] at ht
      subst t
      exact ⟨l,h,by omega⟩
    | hq x m k =>
      simp only [run,mem_support_bind_iff] at ht
      obtain ⟨p,hp,ht⟩ := ht
      obtain ⟨r,hr,le⟩ := ih l (k p.1) p.2 (inv_hqStep P x m h p hp) ht
      exact ⟨r,hr,by omega⟩
    | sign m k =>
      cases l with
      | zero =>
        simp only [run,support_pure,Set.mem_singleton_iff] at ht
        subst t
        exact ⟨0,h,by omega⟩
      | succ l =>
        simp only [run,mem_support_bind_iff] at ht
        obtain ⟨p,hp,ht⟩ := ht
        obtain ⟨r,hr,le⟩ := ih l (k p.1) p.2 (inv_signStep P m h p hp) ht
        exact ⟨r,hr,by omega⟩
    | other k =>
      simp only [run,mem_support_bind_iff] at ht
      obtain ⟨u,hu,ht⟩ := ht
      obtain ⟨r,hr,le⟩ := ih l k u (inv_otherStep P h u hu) ht
      exact ⟨r,hr,by omega⟩

theorem restricted (P : Prm G D) (b e : List D) (q : ℕ)
    (adv : Adv G Msg D) (t : St G Msg D)
    (ht : t ∈ support (run P adv q b.length (initSt b e))) :
    Inv (b.take q) e 0 {t with bRest := t.bRest.take (q-t.core.basePops.length)} := by
  obtain ⟨r,hr,le⟩ := remain P b e q b.length adv _ (inv_init b e _ le_rfl) t ht
  refine ⟨hr.core,?_,Nat.zero_le _,hr.hrest,hr.hval⟩
  have len := congrArg List.length hr.hbase
  simp only [List.length_append,List.length_reverse] at len
  have h := hr.hsrem
  change t.core.basePops.reverse ++ t.bRest.take (q-t.core.basePops.length) = b.take q
  rw [←hr.hbase,List.take_append,List.length_reverse,
    List.take_of_length_le (l:=t.core.basePops.reverse) (by rw [List.length_reverse]; omega)]

theorem prefixBad (P : Prm G D) (b e : List D) (q : ℕ)
    (adv : Adv G Msg D) (t : St G Msg D)
    (ht : t ∈ support (run P adv q b.length (initSt b e)))
    (covered : List D → D → Prop)
    (mono : ∀ a b g, (∀ y ∈ a, y ∈ b) → covered a g → covered b g)
    (cap : t.core.early.length ≤ e.length) (bad : detBad covered t.core) :
    t.core.otherBad = true ∨ (∃ j ∈ t.core.tag3, covered (b ++ e) j.2.2) ∨
      ∃ k, k < t.core.early.length ∧ Xk covered (b.take q) e k := by
  rcases detBad_imp covered mono (restricted P b e q adv t ht) cap bad with a|⟨j,hj,c⟩|d
  · exact .inl a
  · refine .inr (.inl ⟨j,hj,mono _ _ _ ?_ c⟩)
    intro y hy
    exact List.mem_append.mpr ((List.mem_append.mp hy).imp List.mem_of_mem_take id)
  · exact .inr (.inr d)
#print axioms prefixBad
end
end Short2755.Primary.RootGame.Counter92
