import Uniform2754OrderedSchedule

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
open Contacts Finset Batch Return.OrbitBill
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

open _root_.Uniform2754.PriceBridge.OrderedReserve (Schedule discard)

def symmetric (S : Schedule) : Prop :=
  ∀ k n p i y (b : Bucket n) (σ : Equiv.Perm (Fin n)),
    S k n p i y b → S k n p i y (b ∘ σ)

variable (S : Schedule) (k : Fin 3) (n j : ℕ) (m : Fin 9) (y : Ticket)

def kept (b : Bucket n) := ¬ excluded k n (cuts j) (_root_.Uniform2754.PriceBridge.OrderedReserve.discard S k n j m) y b

theorem shift_kept (hs : symmetric S) (b : Bucket n) (σ : Equiv.Perm (Fin n))
    (h : kept S k n j m y b) : kept S k n j m y (b ∘ σ) := by
  intro he
  apply h
  rcases he with ⟨d,hd,large⟩ | ⟨i,hi,hit⟩
  · left
    refine ⟨d,hd,large.trans ?_⟩
    apply card_le_card_of_injOn σ
    · intro a ha
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    exact σ.injective.injOn
  right
  refine ⟨i,hi,?_⟩
  simpa [Function.comp_def] using hs k n _ i y (b ∘ σ) σ.symm hit

variable (g : List Cover.Tile)

def fixedKept (f : Fin g.length ↪ Fin n) (b : Bucket n) :=
  fixedRole k y j g f b ∧ kept S k n j m y b

theorem shift_fixed (hs : symmetric S) (f r : Fin g.length ↪ Fin n) :
    probability (fixedKept S k n j m y g f) ≤ probability (fixedKept S k n j m y g r) := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair r f r.injective f.injective
  have e : probability (fixedKept S k n j m y g r) =
      probability (fun b => fixedKept S k n j m y g r (b ∘ σ)) := by
    unfold probability avg
    congr 1
    exact (Equiv.sum_comp (shiftBucket σ) (fun b => Masks.ind (fixedKept S k n j m y g r b))).symm
  rw [e]
  apply probMono
  rintro b ⟨⟨p,d⟩,q⟩
  exact ⟨⟨shiftSides k y j σ b p,fun i => by rw [Function.comp_apply,hσ];exact d i⟩,
    shift_kept S k n j m y hs b σ q⟩

def shapePrice :=
  if h : g.length ≤ n then
    (n.descFactorial g.length : ℚ) * probability (fixedKept S k n j m y g (Fin.castLEEmb h))
  else 0

theorem per_shape (hs : symmetric S) :
    probability (fun b => ∃ f, fixedKept S k n j m y g f b) ≤ shapePrice S k n j m y g := by
  unfold shapePrice
  split
  next h =>
    refine le_trans (bucketUnion _ univ (fixedKept S k n j m y g)
      (fun _ => probability (fixedKept S k n j m y g (Fin.castLEEmb h)))
      (fun _ ⟨f,a⟩ => ⟨f,mem_univ _,a⟩) (fun f _ => shift_fixed S k n j m y g hs f _)) ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_embedding_eq,
      Fintype.card_fin,Fintype.card_fin]
  next h =>
    have none (f : Fin g.length ↪ Fin n) : False := by
      apply h
      simpa using Fintype.card_le_of_embedding f
    have z (b : Bucket n) : ¬ ∃ f, fixedKept S k n j m y g f b := fun ⟨f,_⟩ => none f
    simp [probability,avg,Masks.ind,z]

#print axioms per_shape
