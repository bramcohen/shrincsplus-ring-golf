import Uniform2754ChainLateProofSelected
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

variable (k : Fin 3) {n i m : ℕ} (x : Ticket)
theorem fixedPruned (Q : ℚ) (nonneg : 0≤Q) (A : Bucket n → Prop) (g : List Cover.Tile)
    (rate : Fin n → ℚ)
    (each : ∀ b xs, A b → realization k x i 11 b xs → xs.map Cover.forget=g →
      probability (fun b => A b ∧ shape k (Event.path k x) i (kept g.length xs) b) ≤
        Q * ∏ a ∈ owners (kept g.length xs), rate a)
    (pos : ∀ a, 0≤rate a) :
    probability (shapeEvent k x i 11 A g) ≤ Q * orderedCost univ rate (g.length-2) := by
  let B := fun S (σ : Equiv.Perm (Fin (g.length-2))) (b : Bucket n) =>
    A b ∧ ∃ xs, realization k x i 11 b xs ∧ xs.map Cover.forget=g ∧
      owners (kept g.length xs)=S ∧ keys S σ=(kept g.length xs).map Cover.Mark.key
  apply orderedUnion _ _ _ _ _ B
  · dsimp only [B]
    rintro b ⟨a,xs,e,v⟩
    have z := keptCode e g.length (by rw [←v,List.length_map])
    obtain ⟨σ,q⟩ := z.2
    exact ⟨_,z.1,σ,a,xs,e,v,rfl,q⟩
  intro S hS σ
  by_cases t : ∃ b, B S σ b
  · obtain ⟨b,a,xs,e,v,q,keysEq⟩ := t
    have bound := each b xs a e v
    rw [q] at bound
    refine le_trans ?_ bound
    apply probMono
    rintro c ⟨d,ys,f,l,_,eq⟩
    have same : kept g.length xs = kept g.length ys := uniqueMarks (by rw [sameLabels,sameLabels,v,l]) (keysEq.symm.trans eq)
    rw [same]
    exact ⟨d,fun _ hm => (Cover.Band.Trail.after _ f _ (member hm)).1.2.2.2⟩
  have zero : probability (B S σ)=0 := by simp [probability,avg,Masks.ind,not_exists.mp t]
  rw [zero]
  exact mul_nonneg nonneg (prod_nonneg (fun a _ => pos a))

theorem bySizePruned (Q : ℚ) (nonneg : 0≤Q) (A : Bucket n → Prop)
    (rate : Fin n → ℚ)
    (each : ∀ b xs, A b → realization k x i 11 b xs → xs.length=m →
      probability (fun b => A b ∧ shape k (Event.path k x) i (kept m xs) b) ≤
        Q * ∏ a ∈ owners (kept m xs), rate a)
    (pos : ∀ a, 0≤rate a) :
    probability (bySize k x i 11 m A) ≤
      (templates 11 m).card * (Q * orderedCost univ rate (m-2)) := by
  let s := (templates 11 m).filter (fun g => g.length=m)
  have nn : 0≤orderedCost univ rate (m-2) := by
    unfold orderedCost subsetCost
    exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => prod_nonneg (fun a _ => pos a)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show s.card ≤ (templates 11 m).card from card_filter_le ..))
    (mul_nonneg nonneg nn))
  rw [←nsmul_eq_mul,←sum_const]
  apply bucketUnion _ s (shapeEvent k x i 11 A)
  · rintro b ⟨a,xs,e,rfl⟩
    exact ⟨xs.map Cover.forget,mem_filter.mpr ⟨List.mem_toFinset.mpr (Cover.enumerated e (by decide)),
      List.length_map _⟩,a,xs,e,rfl⟩
  intro g hg
  have len := (mem_filter.mp hg).2
  have cost := fixedPruned k (i:=i) x Q nonneg A g rate
    (fun b xs a e r => by rw [len]; exact each b xs a e (by rw [←len,←r,List.length_map])) pos
  rw [len] at cost
  exact cost
#print axioms bySizePruned
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount
