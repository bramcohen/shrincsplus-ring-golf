import Uniform2754ChainRepairPhysicalArchive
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

def Archive.admits (B : ℕ) (t : Tape) (s g : ℕ) (c : Fin n → Account) (bs : List ℕ)
    (T K : Finset (Fin n)) (x : Fin n → Seed) (u : Archive n) : Prop :=
  staged (goal B t) s c (play ∘ x) (u.orders g c bs) ∧
    (∀ i,i∈K ↔ live (play (x i)) (goal B t) 36=true) ∧
    compatible g u.masks u.tracks (terminalLane T K) bs u.rows

theorem included (h : u.admits B t s g c bs T K x) (inside : x∈Fintype.piFinset S) :
    x∈Fintype.piFinset (u.slice B t s g S c bs) :=
  Fintype.mem_piFinset.mpr fun i => mem_filter.mpr ⟨Fintype.mem_piFinset.mp inside i,(h.1 i).2.1⟩

theorem admitted {E : ℕ → ℕ → ℚ} (h : B≤44) (dates : calendar s bs)
    (tbl : table8 K.card (T.card-K.card) ≤ E K.card (T.card-K.card))
    (pos : 0≤E K.card (T.card-K.card))
    (initial : ∀ i,ready (goal B t) s (S i) (c i))
    (yes : u.admits B t s g c bs T K x) :
    avg (fun A => renewCount B (u.slice B t s g S c bs) T K (switchRanks T v A) t) ≤
      u.price S c s g bs T K E := by
  obtain ⟨line,key,ok⟩ := yes
  have low : s ≤ 36 := by cases bs <;> simp only [calendar] at dates <;> omega
  have good (i) := validSound (initial i _ (Subset.refl _)) low
  refine (discountReceipt h tbl pos initial line key).trans ?_
  unfold finalCost Archive.price ledger
  dsimp only
  split
  · rw [←prod_mul_distrib]
    apply mul_le_mul_of_nonneg_right _ pos
    exact prod_le_prod (fun i _ => solvent (endSound (good i) _) _ _ _)
      (fun i _ => telescope (good i) dates ok (line i).1)
  exact le_rfl

theorem afterDraw (h : B≤44) (dates : calendar s bs)
    (physical : ∀ i d,Models (play (shifts b x i)) (goal B (Coins.shift b t)) d (X i d))
    (legal : Wide.Repair.Hybrid.possible p g q f (play ∘ shifts b x) (goal B (Coins.shift b t)) R bs us)
    (start : ∀ i,(c i).hot=live (play (shifts b x i)) (goal B (Coins.shift b t)) s)
    (key : ∀ i,i∈K ↔ live (play (shifts b x i)) (goal B (Coins.shift b t)) 36=true) :
    let m := Wide.Repair.missing (play ∘ shifts b x) (goal B (Coins.shift b t)) R
    (truncate X m bs us).admits B t s g c bs T K x := by
  intro m
  have endOK (i) : (terminalLane T K i).honest (play (shifts b x i)) (goal B (Coins.shift b t)) 36 := by
    unfold Lane.honest
    rw [←key]
    unfold terminalLane
    by_cases j : i∈K <;> by_cases l : i∈T <;> simp [j,l]
  obtain ⟨ok,_⟩ := restore dates legal physical endOK
  have line : staged (goal B (Coins.shift b t)) s c (play ∘ shifts b x) (acts g c m X bs us) :=
    fun i => compile i (X i) dates legal (fun d _ => physical i d) (start i)
  let l := truncate X m bs us
  obtain ⟨e,_,y⟩ := project (g:=g) (m:=l.masks) (m':=m) (X:=l.tracks) (Y:=X)
    (bs:=bs) us (terminalLane T K) (fun d hd => by simp [l,truncate,hd])
  have eq : l.orders g c bs=acts g c m X bs us := funext fun i => e i (c i)
  have sw : same44 (goal B (Coins.shift b t)) (goal B t) := sameGoal t (fstBits b.1) h
  have sx (i) : same44 (play (shifts b x i)) (play (x i)) := sameSeed _ _
  refine ⟨?_,fun i => (key i).trans (iff_of_eq (congrArg (·=true) (mirrorLive le_rfl (sx i) sw))),y.mpr ok⟩
  rw [eq]
  exact mirrorStage line sx sw

#print axioms afterDraw
#print axioms admitted
end Coins.Account
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut

