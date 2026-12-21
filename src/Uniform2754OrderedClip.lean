import Alias29ContactsPairSite
import Uniform2754OrderedAverage
import Uniform2754ChainRepairPhysicalPiece

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
open Contacts Finset Batch Paired Return.OrbitBill
open OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

section
variable {n : ℕ}

/-- A physical helper qualifies at boundary d if centered twelve steps
earlier (or initially), or at one of the three contact sites since then. -/
def qualifiesAt (k : Fin 3) (y a : Ticket) (d : ℕ) : Prop :=
  let w := Event.path k y
  let p := Event.path k a
  p.site (d-12) = w.site (d-12) ∨
    ∃ t ∈ Ico (d-12) d,
      p.site t = pairSite (w.site t) true false ∨
      p.site t = pairSite (w.site t) false false ∨
      p.site t = pairSite (w.site t) (w.dir (t-1)) true

/-- The endpoint review stops ordinary checks at 32 for the fine rows and 36 otherwise. -/
def cuts (j : ℕ) : Finset ℕ :=
  if j < 32 then {12,16,20,24,28,32} else {12,16,20,24,28,32,36}

def overflow (k : Fin 3) (dates : Finset ℕ) (y : Ticket) (b : Bucket n) : Prop :=
  ∃ d ∈ dates, 29 ≤ (univ.filter fun i => qualifiesAt k y (b i) d).card

def physicalEvent (k : Fin 3) (j : ℕ) (m : Fin 9) (y : Ticket) (b : Bucket n) :=
  completeClass j (OrbitLimits.Suffix.AnyCut.Forest.Physical.span j) (span_le j) m k n b y

def covered (k : Fin 3) (j : ℕ) (m : Fin 9) (y : Ticket) (b : Bucket n) :=
  ∃ g ∈ templates (OrbitLimits.Suffix.AnyCut.Forest.Physical.span j) (m.val+3), ∃ f : Fin g.length ↪ Fin n, fixedRole k y j g f b

theorem physicalCovered (k : Fin 3) (j : ℕ) (m : Fin 9) (short : m.val < 8)
    (y : Ticket) (b : Bucket n) (e : physicalEvent k j m y b) : covered k j m y b := by
  have len := (counted k n j _ (span_le j) y b _ e).2.1 short
  rw [selected,dif_pos e.1] at len
  obtain ⟨w,_,_⟩ := (physicalShapes k n j _ y b e.1 (span_le j)).choose_spec
  have key := Cover.enumerated w (span_le j)
  unfold covered
  rw [←len]
  exact ⟨_,List.mem_toFinset.mpr key,
    injectRoles k y j (span_le j) b ⟨e.1.1.2,fun t _ l => e.1.1.1.1 t l,e.1.1.1.2⟩ _ w (by omega)⟩

#print axioms physicalCovered
end

variable (k : Fin 3) (n j : ℕ) (m : Fin 9)
    (dates : Finset ℕ) (dropped : Ticket → Bucket n → Prop)

def excluded (y : Ticket) (b : Bucket n) := overflow k dates y b ∨ dropped y b

def debit : ℚ := Load.unitCap k * avg (fun y =>
  probability (fun b : Bucket n => physicalEvent k j m y b ∧ excluded k n dates dropped y b))

def clipCost : ℚ := Load.unitCap k * avg (fun y =>
  probability (fun b : Bucket n => physicalEvent k j m y b ∧ overflow k dates y b))

def skipCost : ℚ := Load.unitCap k * avg (fun y =>
  probability (fun b : Bucket n =>
    physicalEvent k j m y b ∧ ¬ overflow k dates y b ∧ dropped y b))

theorem debit_eq : debit k n j m dates dropped =
    clipCost k n j m dates + skipCost k n j m dates dropped := by
  unfold debit clipCost skipCost
  rw [← mul_add, ← avgPlus]
  apply congrArg (fun f : Ticket → ℚ => Load.unitCap k * avg f)
  funext y
  unfold probability
  rw [← avgPlus]
  apply congrArg avg
  funext b
  by_cases h : overflow k dates y b <;> simp [excluded,Masks.ind,h]

def retained (y : Ticket) := count (fun b : Bucket n =>
  covered k j m y b ∧ ¬ excluded k n dates dropped y b)

def AverageBound (R : ℚ) : Prop := Fits n (retained k n j m dates dropped) R

theorem splitPiece :
    OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n j m =
      Load.unitCap k * avg (fun y => probability (fun b : Bucket n =>
        physicalEvent k j m y b ∧ ¬ excluded k n dates dropped y b)) +
      debit k n j m dates dropped := by
  unfold OrbitLimits.Suffix.AnyCut.Forest.Physical.piece debit
  rw [targetCost, ← mul_add, ← avgPlus]
  apply congrArg (fun f : Ticket → ℚ => Load.unitCap k * avg f)
  funext y
  unfold probability
  rw [← avgPlus]
  apply congrArg avg
  funext b
  by_cases h : excluded k n dates dropped y b <;> simp [physicalEvent,Masks.ind,h]

theorem clippedPiece (short : m.val < 8) (R : ℚ)
    (h : AverageBound k n j m dates dropped R) :
    OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n j m ≤
      Load.unitCap k * R + debit k n j m dates dropped := by
  rw [splitPiece k n j m dates dropped]
  refine add_le_add ?_ le_rfl
  apply mul_le_mul_of_nonneg_left _ (Load.capPos k)
  unfold AverageBound at h
  refine le_trans (avgMono ?_) h.mean
  intro y
  have u := probability_count (fun b : Bucket n =>
    covered k j m y b ∧ ¬ excluded k n dates dropped y b)
  unfold retained denominator
  rw [← u]
  exact probMono fun b hb => ⟨physicalCovered k j m short y b hb.1,hb.2⟩

/-- The two review batches have different final qualifier boundaries. -/
def Reviewed (R : ℚ) := AverageBound k n j m (cuts j) dropped R

theorem reviewedPiece (short : m.val < 8) (R : ℚ)
    (h : Reviewed k n j m dropped R) :
    OrbitLimits.Suffix.AnyCut.Forest.Physical.piece k n j m ≤
      Load.unitCap k * R + (clipCost k n j m (cuts j) + skipCost k n j m (cuts j) dropped) := by
  rw [← debit_eq]
  exact clippedPiece k n j m (cuts j) dropped short R h

#print axioms reviewedPiece
#print axioms debit_eq
#print axioms splitPiece
#print axioms clippedPiece
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrderedViews
