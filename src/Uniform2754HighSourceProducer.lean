import Uniform2754HighSourceCoding
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
open Contacts Batch Finset
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

variable (k : Fin 3) {n i h m : ℕ} (x : Ticket)
def realization (i h : ℕ) (b : Bucket n) (xs : List (Cover.Mark (Fin n))) :=
  Cover.Complete (firstFrame k x i) (Event.tapes k b) (i+1) h xs

def shapeEvent (i h : ℕ) (A : Bucket n → Prop) (g : List Cover.Tile) (b : Bucket n) :=
  A b ∧ ∃ xs, realization k x i h b xs ∧ xs.map Cover.forget=g

theorem fixedCode (Q : ℚ) (nonneg : 0≤Q) (A : Bucket n → Prop) (g : List Cover.Tile)
    (rate : Fin n → ℚ) (hh : h≤11) (short : h≤10 ∨ g.length≤11)
    (each : ∀ b xs, A b → realization k x i h b xs → xs.map Cover.forget=g →
      probability (fun b => A b ∧ shape k (Event.path k x) i xs b) ≤
        Q * ∏ a ∈ owners xs, rate a)
    (pos : ∀ a, 0≤rate a) :
    probability (shapeEvent k x i h A g) ≤ Q * orderedCost univ rate g.length := by
  let B := fun S (σ : Equiv.Perm (Fin g.length)) (b : Bucket n) =>
    A b ∧ ∃ xs, realization k x i h b xs ∧ xs.map Cover.forget=g ∧
      owners xs=S ∧ keys S σ=xs.map Cover.Mark.key
  apply orderedUnion _ _ _ _ _ B
  · dsimp only [B]
    rintro b ⟨a,xs,e,rfl⟩
    have z := menuCode e hh (by simpa using short)
    obtain ⟨σ,q⟩ := z.2.2
    have u := z.2.1
    rw [List.length_map]
    exact ⟨_,u,σ,a,xs,e,rfl,rfl,q⟩
  intro S hS σ
  by_cases t : ∃ b, B S σ b
  · obtain ⟨b,a,xs,e,v,q,keysEq⟩ := t
    have bound := each b xs a e v
    rw [q] at bound
    refine le_trans ?_ bound
    apply probMono
    rintro c ⟨d,ys,f,l,_,eq⟩
    have same := uniqueMarks (v.trans l.symm) (keysEq.symm.trans eq)
    rw [same]
    exact ⟨d,fun _ hm => (Cover.Band.Trail.after _ f _ hm).1.2.2.2⟩
  have zero : probability (B S σ)=0 := by simp [probability,avg,Masks.ind,not_exists.mp t]
  rw [zero]
  exact mul_nonneg nonneg (prod_nonneg (fun a _ => pos a))

def templates (h m : ℕ) := (Cover.routes h (min h (m-1)) m (-1) 0).toFinset
def bySize (i h m : ℕ) (A : Bucket n → Prop) (b : Bucket n) :=
  A b ∧ ∃ xs, realization k x i h b xs ∧ xs.length=m

theorem bySizeBound (Q : ℚ) (nonneg : 0≤Q) (A : Bucket n → Prop)
    (rate : Fin n → ℚ) (hh : h≤11) (short : h≤10 ∨ m≤11)
    (each : ∀ b xs, A b → realization k x i h b xs → xs.length=m →
      probability (fun b => A b ∧ shape k (Event.path k x) i xs b) ≤
        Q * ∏ a ∈ owners xs, rate a)
    (pos : ∀ a, 0≤rate a) :
    probability (bySize k x i h m A) ≤
      (templates h m).card * (Q * orderedCost univ rate m) := by
  let s := (templates h m).filter (fun g => g.length=m)
  have nn : 0≤orderedCost univ rate m := by
    unfold orderedCost subsetCost
    exact mul_nonneg (by positivity) (sum_nonneg (fun _ _ => prod_nonneg (fun a _ => pos a)))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (show s.card ≤ (templates h m).card from card_filter_le ..))
    (mul_nonneg nonneg nn))
  rw [←nsmul_eq_mul,←sum_const]
  apply bucketUnion _ s (shapeEvent k x i h A)
  · rintro b ⟨a,xs,e,rfl⟩
    exact ⟨xs.map Cover.forget,mem_filter.mpr ⟨List.mem_toFinset.mpr (Cover.enumerated e hh),
      List.length_map _⟩,a,xs,e,rfl⟩
  intro g hg
  have len := (mem_filter.mp hg).2
  have cost := fixedCode k (i:=i) x Q nonneg A g rate hh (by omega)
    (fun b xs a e r => each b xs a e (by rw [←len,←r,List.length_map])) pos
  rw [len] at cost
  exact cost
#print axioms bySizeBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource
