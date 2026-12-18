import Alias29PinWideRestrict
import Alias29PinWideAdmit
namespace Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
open Contacts Cover PhysicalRanks Finset Paired Paths _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000
set_option maxRecDepth 10000
variable {H X : Type} [Fintype H] [DecidableEq H] {p : X → Path} {S : H → Finset X}
    {w : Path} {R : Ranks H} {g : H → Status} {W : H → Bool → ℚ}



variable {a : H → Path} {q z u : ℕ} {r : H → Run}
def deficient (r : H → Run) (i : Fin 11) (x : Row H i) (d : Fin 4) :=
  ¬hitDigit i.val (fun j => .plain (r j)) x.1 x.2 d
def approved (s q z : ℕ) (D : Fin 4 → Prop) (r : H → Run) (o : H → Option Ticket) :=
  Roster s q z D (univ.filter fun j => r j ≠ .dark) o ∧ ∀ j t,o j=some t → r j=.dark
theorem approve {i : Fin 11} (x : Row H i) (model : ∀ j,Models (a j) w (4*i.val) (r j))
    (h : permits a w (4*i.val) q z (fun d => d ∈ loss a w i x)) :
    ∃ o, approved (4*i.val) q z (deficient r i x) r o ∧ meets a w (4*i.val) o := by
  obtain ⟨o,g,m⟩ := h
  have f : (fun d => d ∈ loss a w i x) = deficient r i x := by
    funext d
    simp only [loss,mem_filter,mem_univ,true_and,deficient,
      oneDigit a w i.val (r:=fun j => Choice.plain (r j)) (fun j => ⟨model j,trivial⟩) x.1 x.2 d]
  have eq : busy a w (4*i.val) = univ.filter fun j => r j ≠ .dark := by
    ext j
    simp only [busy,mem_filter,mem_univ,true_and,ne_eq]
    apply not_congr
    refine ⟨fun m => ?_,fun h => h ▸ model j⟩
    by_contra ne
    obtain ⟨_,l,u⟩ := Run.span (model j).1 ne
    exact Run.definite (model j).1 le_rfl l (((model j).2 _ (l.trans_le u)).symm.trans
      (m.2 _ (l.trans_le u)))
  rw [f,eq] at g
  refine ⟨o,⟨g,?_⟩,m⟩
  intro j t ht
  by_contra ne
  obtain ⟨_,l,u⟩ := Run.span (model j).1 ne
  exact Run.definite (model j).1 le_rfl l (((model j).2 _ (l.trans_le u)).symm.trans
    ((m j t ht).1.2 _ (l.trans_le u)))
def finalValue (w : Path) (a : H → Path) := avg (finalMean w a)
theorem finalNN (w : Path) (a : H → Path) : 0 ≤ finalValue w a := by
  unfold finalValue finalMean avg Masks.ind
  repeat' first | apply div_nonneg _ (Nat.cast_nonneg _) | apply sum_nonneg;intro _ _
  split <;> norm_num
theorem auction [DecidableEq X] (V : H → Finset X)
    (model : ∀ j,∀ x ∈ V j,Models (p x) w 32 (r j)) (x : Row H 8) (q z : ℕ) :
    ∃ A : Finset (H → Option Ticket),
      (∀ o ∈ A, approved 32 q z (deficient r 8 x) r o) ∧
      (∑ a ∈ Fintype.piFinset V,
        Masks.ind (permits (p ∘ a) w 32 q z (fun d => d ∈ loss (p ∘ a) w 8 x)) *
          finalValue w (p ∘ a)) ≤
      ∑ o ∈ A,∑ a ∈ Fintype.piFinset (reserve p V w o),finalValue w (p ∘ a) := by
  let E := fun a => permits (p ∘ a) w 32 q z (fun d => d ∈ loss (p ∘ a) w 8 x)
  let L := (Fintype.piFinset V).filter E
  have existsPlan (a : ↥L) : ∃ o, approved 32 q z (deficient r 8 x) r o ∧
      a.val ∈ Fintype.piFinset (reserve p V w o) := by
    obtain ⟨v,e⟩ := mem_filter.mp a.property
    obtain ⟨o,k,t⟩ := approve (a:=p ∘ a.val) (w:=w) (r:=r) x
      (fun j => model j _ (Fintype.mem_piFinset.mp v j)) e
    exact ⟨o,k,reserveMem v t⟩
  choose f hf using existsPlan
  let A := univ.image f
  refine ⟨A,?_,?_⟩
  · intro o ho
    obtain ⟨a,_,rfl⟩ := mem_image.mp ho
    exact (hf a).1
  simp only [Masks.ind,ite_mul,one_mul,zero_mul,←sum_filter]
  change (∑ a ∈ L,finalValue w (p ∘ a)) ≤ _
  rw [←sum_attach]
  rw [←sum_fiberwise_of_maps_to (show ∀ a ∈ L.attach,f a ∈ A from
    fun _ _ => mem_image_of_mem f (mem_univ _))]
  apply sum_le_sum
  intro o _
  let B := L.attach.filter (fun a => f a=o)
  rw [←sum_image (f:=fun a => finalValue w (p ∘ a)) (g:=Subtype.val)
    (show Set.InjOn Subtype.val (B : Set ↥L) from Subtype.val_injective.injOn)]
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => finalNN _ _)
  intro a ha
  obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
  rw [←(mem_filter.mp hb).2]
  exact (hf b).2
#print axioms auction
end
end Short2755.Primary.RootGame.Alias29.Reentry.Partial.Flex.Wide
