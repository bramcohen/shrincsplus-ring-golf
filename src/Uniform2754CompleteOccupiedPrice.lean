import Uniform2754CompleteCenterAdmission
import Uniform2754CompleteIdleArchive
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
open Finset Contacts Cover Batch
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple
open Reentry.Partial Reentry.Partial.Flex Reentry.Partial.Flex.Wide.Repair
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 10000
variable {n B s : ℕ} {a w : Contacts.Path} {k : Fin 3} {r x : Ticket}

namespace Coins.Account
open PhysicalRanks Paired Wide.Repair.Hybrid Paths
variable {bs : List ℕ} {us : Atlas (Fin n)} {m m' : Masks} {g : ℕ} {X Y : Tracks n}
    {z : Lanes n} {K T : Finset (Fin n)} {v : DrawRanks n} {S : Fin n → Finset Seed}
    {t : Tape} {c : Fin n → Account} {a : Fin n → Contacts.Path} {q f : ℕ}
    {R : Ranks (Fin n)} {p : Choose (Fin n)} {M : Policies} {u : Archive n}
    {x : Fin n → Seed} {b : Bonus n}
open Coins.Density

theorem occupiedCenter {C : Finset (Fin n)}
    (yes : u.admits B t s g (startAccount C) bs T K x) :
    C ⊆ u.occupied g bs T K := by
  intro i hi
  have key := (anchor yes i).mpr (by rw [startAccount,if_pos hi];rfl)
  exact mem_filter.mpr ⟨mem_univ _,by rw [key];decide⟩

theorem centerReserve (C : Finset (Fin n)) (z : Lanes n)
    (A : Finset (Fin n)) (active : ∀ i, i ∈ A ↔ z i ≠ .none) (sub : C ⊆ A)
    (S : Fin n → Finset Seed) (s B : ℕ) (t : Tape) (i : Fin n) :
    reserve (centerSlice s B C t (Density.expand S A) i).card (startAccount C i) s (z i) =
      if i ∈ A then (2 : ℚ)^46 else (S i).card := by
  by_cases mem : i ∈ A
  · rw [reserve,if_neg ((active i).mp mem),if_pos mem]
    by_cases hi : i ∈ C <;>
      simp [startAccount,hi,Account.price,far,distant,Account.fee,Credit.fee]
  have no : i ∉ C := fun h => mem (sub h)
  have eq : z i = .none := by by_contra h;exact mem ((active i).mpr h)
  simp [reserve,eq,startAccount,no,settle,centerSlice,Density.expand,mem]

theorem baseProduct (A : Finset (Fin n)) (S : Fin n → Finset Seed) (l : ℕ) :
    (∏ i ∈ A, Density.baseRate l S i) * (∏ i, if i ∈ A then (2 : ℚ)^46 else (S i).card) =
      (∏ i, ((S i).card : ℚ)) / ((2 : ℚ)^l)^A.card := by
  have eq : (∏ i ∈ A, Density.baseRate l S i) = ∏ i, if i ∈ A then Density.baseRate l S i else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter]
  have pow : ((2 : ℚ)^l)^A.card = ∏ i, if i ∈ A then (2 : ℚ)^l else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,prod_const]
  rw [eq,pow,← prod_mul_distrib,← prod_div_distrib]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : i ∈ A
  · simp only [if_pos hi,Density.baseRate]
    field_simp
  simp [hi]

def Archive.tailPrice (g : ℕ) (bs : List ℕ) (T K : Finset (Fin n))
    (E : ℕ → ℕ → ℚ) (u : Archive n) :=
  if K ⊆ T then (∏ i, traceRate g u.masks u.tracks (terminalLane T K) i bs u.rows) *
    E K.card (T.card-K.card) else 0

theorem occupiedPrice (l : ℕ) (S : Fin n → Finset Seed) (E : ℕ → ℕ → ℚ)
    {C : Finset (Fin n)} (yes : u.admits B t s g (startAccount C) bs T K x) :
    let A := u.occupied g bs T K
    (∏ i ∈ A, Density.baseRate l S i) *
      u.price (centerSlice s B C t (Density.expand S A)) (startAccount C) s g bs T K E =
    ((∏ i, ((S i).card : ℚ)) / ((2 : ℚ)^l)^A.card) * u.tailPrice g bs T K E := by
  let A := u.occupied g bs T K
  have mem (i) : i ∈ A ↔ u.initial g bs T K i ≠ .none := by simp [A,Archive.occupied]
  have eq := centerReserve C (u.initial g bs T K) A mem (occupiedCenter yes) S s B t
  unfold Archive.price ledger Archive.tailPrice
  dsimp only
  split
  · unfold Archive.initial at eq
    unfold A at eq
    simp only [eq]
    rw [← mul_assoc,← mul_assoc,baseProduct,mul_assoc]
  simp

#print axioms occupiedPrice
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut
