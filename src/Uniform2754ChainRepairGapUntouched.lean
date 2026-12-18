import Uniform2754HighSourceMarker
namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.GapReceipt
open Contacts Finset Batch
open _root_.Alias29.Digest (Ticket)
open _root_.Short2755.Primary.RootGame.Alias29.Geometry
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000
variable (k : Fin 3) {n : ℕ}
open _root_.Alias29.Digest (Ranks Route)

def Separate (x : Ticket) (H : Ticket → Prop) :=
  ∃ R : Ranks → Prop,H=(fun y => Event.owner k y ≠ Event.owner k x ∧ R y.2)

theorem separateTrue (x : Ticket) : Separate k x (fun y => Event.owner k y ≠ Event.owner k x) :=
  ⟨fun _ => True,by simp⟩

theorem rankFactor (P : Ticket → Prop) (R : Ranks → Prop)
    (same : ∀ x y : Ticket,x.1=y.1 → P x=P y) :
    probability (fun x => P x ∧ R x.2) = probability P * probability R := by
  unfold probability
  rw [avgProd,avgProd (A:=_root_.Alias29.Digest.Route) (B:=Ranks),mul_comm _ (avg _),←avgTimes]
  refine congrArg avg (funext fun a => ?_)
  rw [mul_comm,←avgTimes]
  refine congrArg avg (funext fun b => ?_)
  have eq : (fun i => Masks.ind (P (a,i))) = fun _ : Ranks => Masks.ind (P (a,b)) :=
    funext fun i => congrArg Masks.ind (same _ _ rfl)
  rw [eq,avgConst]
  unfold Masks.ind
  split_ifs <;> first | norm_num;done | tauto
theorem offRank (i : ℕ) (x : Ticket) (s : Finset (Fin n))
    (z : Fin n → Cover.Mark (Fin n)) (H : Fin n → Ticket → Prop)
    (untouched : ∀ a ∈ s, Separate k x (H a))
    (valid : ∀ a ∈ s, 0≤(z a).x ∧ (z a).x ≤ size (z a).i ∧ i+1+(z a).i ≤44) :
    probability (fun b : Bucket n => history H b ∧
      ∀ a ∈ s, matchesAt k (Event.path k x) i (z a) (b a)) ≤
      probability (history H) * (degreeScale k.val (i+1)/2048)^s.card := by
  let P := fun a => matchesAt k (Event.path k x) i (z a)
  let q := degreeScale k.val (i+1)/2048
  have each (a : Fin n) (ha : a∈s) :
      probability (fun y => H a y ∧ P a y) ≤ probability (H a) * q := by
    obtain ⟨R,e⟩ := untouched a ha; rw [e]
    obtain ⟨l,u,h⟩ := valid a ha
    let B := fun y => Event.owner k y ≠ Event.owner k x
    rw [show (fun y => (Event.owner k y ≠ Event.owner k x ∧ R y.2) ∧ P a y) =
      fun y => (B y ∧ P a y) ∧ R y.2 by ext;unfold B;tauto,
      rankFactor _ R (by rintro ⟨b,m⟩ ⟨c,v⟩ (e : b=c);subst c;rfl),
      rankFactor _ R (by rintro ⟨b,m⟩ ⟨c,v⟩ (e : b=c);subst c;rfl),mul_right_comm (probability B)]
    exact mul_le_mul_of_nonneg_right (offMarker k i x (z a) l u h) (probNN _)
  have g := historyHit s s (Subset.refl _) H P (fun _ => q) each
  rw [prod_const] at g
  refine le_trans ?_ g
  apply probMono
  exact fun b h => ⟨h.1, fun a ha => mem_filter.mpr ⟨ha,h.2 a ha⟩⟩
#print axioms offRank
end
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.GapReceipt
