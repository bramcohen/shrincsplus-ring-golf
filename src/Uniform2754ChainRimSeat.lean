import Uniform2754ChainRimOrder
import Uniform2754ChainRimDirect
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
open Finset Contacts Cover Batch Paths
open Reentry.Partial Reentry.Partial.Flex PhysicalRanks Paired
open Assignment Pool Pool.BidRow Signed
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 14000


variable {J : Type} [Fintype J] [DecidableEq J] {q d e r : ℕ}

def Seat (q d e r : ℕ) (f : J → Bool → ℚ) (costs : Vectors) (bill : ℚ) :=
  ∃ (K : J → ℚ × Cost) (p v a z : List J),
  let L := ((p++v)++a)++z
  L.Nodup ∧ (∀ j,j ∈ L) ∧ p.length ≤ 1 ∧
  (a = [] ∨ a.length+z.length < d+e-r) ∧ z.length ≤ e ∧
  (∀ j ∈ p,quoted 12 (f j) (K j)) ∧
  (∀ j ∈ v,quoted 256 (f j) (K j)) ∧
  (∀ j ∈ a,quoted (earlyK q d e) (f j) (K j)) ∧
  (∀ j ∈ z,quoted (lateK q d e) (f j) (K j)) ∧
  ((L.map K).map Prod.snd).Perm costs ∧ ((L.map K).map Prod.fst).prod = bill

abbrev Seq (J : Type) [Fintype J] := Equiv.Perm (Fin (Fintype.card J))

def label (σ : Seq J) (i : Fin (Fintype.card J)) := (Fintype.equivFin J).symm (σ i)

theorem assignedSeat {f : J → Bool → ℚ} {costs : Vectors} {bill : ℚ} (hq : q ≤ 28)
    (h : Seat q d e r f costs bill) :
    ∃ (σ : Seq J) (K : Fin (Fintype.card J) → ℚ × Cost),
    (∀ i,quoted (schedule q (Fintype.card J) d e r i.val) (f (label σ i)) (K i)) ∧
      ((List.ofFn K).map Prod.snd).Perm costs ∧ ((List.ofFn K).map Prod.fst).prod = bill := by
  obtain ⟨K,p,v,a,z,h⟩ := h
  dsimp only at h
  obtain ⟨nd,all,hp,ha,hz,s,t,u,w,ord,eq⟩ := h
  obtain ⟨σ,hσ⟩ := arrange _ nd all f K (protectedSeat p v a z hq hp ha hz f K s t u w)
  exact ⟨σ,K ∘ label σ,hσ.1,by rw [show List.ofFn (K ∘ label σ) = _ from hσ.2]; exact ord,
    by rw [show List.ofFn (K ∘ label σ) = _ from hσ.2]; exact eq⟩

variable {D G N W : Type} [Fintype D] [Fintype G] [Fintype N] [Fintype W]
    [DecidableEq D] [DecidableEq G] [DecidableEq N] [DecidableEq W]

def LocalPlan (q c : ℕ) (a : Full D G N W → J → Bool → ℚ)
    (B : Finset G) (r : ℕ) (price : ℚ) : Prop :=
  ∃ (g : D → Cost) (L : List D) (m : N → ℚ) (z : N → ℕ)
    (cs : List Assignment.Block) (Y : Vectors) (X : ℕ → Vectors),
    L.Nodup ∧ L.toFinset=univ ∧ Partition m z univ cs ∧
    (∀ x ∈ Assignment.rows (univ : Finset D) (↥(Bᶜ)) (↥B) N W r,
      Seat q (Fintype.card D) (Fintype.card G) r (a (Assignment.pack B x))
        (Assignment.keep g (earlyShared x) L ++ (Y ++ X (∑ j ∈ support x,z j)))
        ((∏ j ∈ support x,m j)*Assignment.paid g (earlyShared x) L)) ∧
      cell (Fintype.card D) (Fintype.card G) B.card (Fintype.card W) r cs (L.map g) Y X c ≤ price

omit [Fintype D] [Fintype N] [Fintype W] [DecidableEq D] [DecidableEq N] [DecidableEq W] in
theorem patch {S : Type} (σ : ∀ B : Finset G, Side D N W B → S) :
    ∃ f : Full D G N W → S,∀ B x,f (Assignment.pack B x) = σ B x := by
  suffices ∀ y : Full D G N W, ∃ s : S,∀ B x,Assignment.pack B x = y → s = σ B x by
    choose f hf using this
    exact ⟨f,fun B x => hf _ B x rfl⟩
  intro y
  obtain ⟨x,h⟩ := packSurj y
  refine ⟨σ _ x,?_⟩
  intro B x' hx
  have e : B = Assignment.fresh y := by rw [←hx,freshPack]
  subst B
  rw [packInj _ (h.trans hx.symm)]

theorem seatPanel {c : ℕ} {P : ℚ} {a : Full D G N W → J → Bool → ℚ}
    {B : Finset G} (hq : q ≤ 28) (p : LocalPlan q c a B r P) :
    ∃ σ : Full D G N W → Seq J,Panel q c (fun x i => a x (label (σ x) i)) B r P := by
  obtain ⟨g,L,m,z,cs,Y,X,nd,hL,part,s,final⟩ := p
  have s' := fun x h => assignedSeat hq (s x h)
  choose! σ hσ using s'
  obtain ⟨f,hf⟩ := patch (D:=D) (G:=G) (N:=N) (W:=W)
    (fun B' x => if h : B'=B then σ (h ▸ x) else Equiv.refl _)
  refine ⟨f,g,L,m,z,cs,Y,X,nd,hL,part,?_,final⟩
  intro x hx
  simp only [hf,dif_pos rfl]
  exact hσ x hx

#print axioms seatPanel
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Seam.PhysicalSum.ChainRim
