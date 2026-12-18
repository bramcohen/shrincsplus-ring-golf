import Uniform2754ChainOrderedProofIssued
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
open Finset Contacts Batch Paths
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000
open Reentry.Uniform2754.HighSource
open Reentry.Uniform2754.HighSource.OrbitLimits.Suffix.AnyCut.Forest.Physical
open _root_.Short2755.Primary.RootGame.Alias29.Geometry Cover
open Reentry.Uniform2754.HighSource.LateCount.Full
open _root_.Short2755.Primary.RootGame.Alias29 (Site)
variable {n j h : ℕ} {k : Fin 3} {x : Ticket} {b : Bucket n}
    {xs : List (Cover.Mark (Fin n))} (v : Population k n j x)

theorem buildClock (e : realization k x j h b xs) (hh : h ≤ 11) (hl : xs.length ≤ 11)
    (near : Cover.Mark (Fin n)) (hm : near ∈ xs) :
    ∃ c : Clock xs, c.near=near ∧ ∀ z ∈ xs, c.depth z.key=z.i := by
  have eq (z : Cover.Mark (Fin n)) (hz : z ∈ xs) : heads xs z.key=z := by
    have q := headSpec z.key (owns hz)
    obtain ⟨a,ha⟩ := List.mem_iff_get.mp q.1
    obtain ⟨u,hu⟩ := List.mem_iff_get.mp hz
    have p : a=u := Cover.distinct e hh hl (show (xs.get a).key = (xs.get u).key by
      rw [ha,hu]; exact q.2.1)
    exact ha.symm.trans ((congrArg xs.get p).trans hu)
  refine ⟨⟨near,hm,fun a => (heads xs a).i,fun z hz => ?_,?_⟩, rfl, ?_⟩
  · rw [eq z hz]
  · rw [eq near hm]
  intro z hz
  exact congrArg Cover.Mark.i (eq z hz)

def recent (c : Clock xs) (D : Fin n → ℕ) (a : Fin n) :=
  1 / (2:ℚ)^(min 11 (D a-c.start a))

def slot (c : Clock xs) (B : Bool) (S : Finset (Fin n)) (T : Fin n → ℕ) (Y : Fin n → Site)
    (b : Bucket n) :=
  Reentry.Uniform2754.HighSource.history (issued v c B) b ∧
  ∀ a ∈ S, (Event.path k (b a)).site (T a)=Y a

theorem slotBound (c : Clock xs) (B : Bool) (S : Finset (Fin n)) (D T : Fin n → ℕ)
    (Y : Fin n → Site) (hh : h ≤ 11) (last : j+h ≤ 45)
    (hb : Reentry.Uniform2754.HighSource.history v.H b) (e : realization k x j h b xs)
    (ok : ∀ a ∈ S, c.start a ≤ D a ∧ j+1+D a ≤ T a ∧ T a ≤ 46) :
    probability (slot v c B S T Y) ≤
      probability (Reentry.Uniform2754.HighSource.history v.H) * Reentry.Uniform2754.HighSource.sizeFactor xs.length *
      (∏ a ∈ owners xs, v.unit a) * (1/2) * ∏ a ∈ S, recent c D a := by
  let P := fun a y => (Event.path k y).site (T a)=Y a
  have each (a : Fin n) (m : a ∈ S) :
      probability (fun y => issued v c B a y ∧ P a y) ≤
      probability (issued v c B a) * recent c D a := by
    obtain ⟨l,u,t⟩ := ok a m
    apply le_trans (pointAfter (issuedFree v c B e last a) (by omega) t (Y a))
    apply mul_le_mul_of_nonneg_left _ (probNN _)
    unfold recent
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine le_trans ?_ ((historyHit S S (Subset.refl _) _ P _ each).trans
    (mul_le_mul_of_nonneg_right ((issuedHalf v c B e last).trans
      (mul_le_mul_of_nonneg_right (markedBound v hh (by omega) hb e) (by norm_num))) 
      (prod_nonneg fun a _ => by unfold recent; positivity)))
  apply probMono
  intro X u
  refine ⟨u.1,?_⟩
  intro i hi
  have add (Q : Fin n → Ticket → Prop) (w : Q i (X i)) : i ∈ liveSet S Q X :=
    mem_filter.mpr ⟨hi,w⟩
  exact add P (u.2 i hi)
#print axioms slotBound
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair.Lag.Physical.Late.Ordered
