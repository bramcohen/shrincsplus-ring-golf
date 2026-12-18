import Uniform2754OutsideTripleRepairTable
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 16000

variable {n : ℕ} {k : Fin 3} {t : ℕ} {r : Ticket} {a : Bucket n}

theorem one {e d : Token} (u : e ∈ tokens) (v : d ∈ tokens) {h : Fin n}
    (x : At k t r e (a h)) (y : At k t r d (a h)) : e=d := by
  obtain ⟨ue,xe⟩ := (mem_tokens _).mp u
  obtain ⟨vd,yd⟩ := (mem_tokens _).mp v
  have g : (firstFrame k r t).marker (Event.tapes k a) (t+1) e.1 (e.2:ℤ) h :=
    ⟨by omega,by unfold size;exact_mod_cast xe,x.2.2⟩
  have p : (firstFrame k r t).marker (Event.tapes k a) (t+1) d.1 (d.2:ℤ) h :=
    ⟨by omega,by unfold size;exact_mod_cast yd,y.2.2⟩
  obtain ⟨eq,ex⟩ := FrameOf.oneMark g p (by omega) (by omega)
  exact Prod.ext eq (by omega)

def Needs (k : Fin 3) (t : ℕ) (r : Ticket) (a : Bucket n)
    (S : Finset (Fin n)) (b : ℕ) (s : Bool) :=
  ∀ z, b ≤ z → z < 24 → ∃ e ∈ tokens, Hits z e ∧ (s=false ∨ ¬ Hits (b-1) e) ∧
    ∃ h ∈ S, At k t r e (a h)

theorem first (h : repair t k n a r) (ht : t<44) (hn : n ≤ 28) :
    Needs k t r a univ 0 false := by
  intro z _ hi
  obtain ⟨e,u,p,l,m⟩ := cover h ht hn hi
  exact ⟨e,u,p,Or.inl rfl,l,mem_univ _,m⟩

/-- Choose the eligible marker reaching furthest right. If the next probe is
adjacent, any marker useful there must have missed the previous probe. -/
theorem greedy {S : Finset (Fin n)} {b : ℕ} {s : Bool}
    (h : Needs k t r a S b s) (hb : b < 24) :
    ∃ e ∈ tokens, active b s e ∧ ∃ i ∈ S, At k t r e (a i) ∧
      Needs k t r a (S.erase i) (jump e) (keep b e) := by
  let A := tokens.toFinset.filter fun e =>
    active b s e ∧ ∃ i ∈ S, At k t r e (a i)
  have ne : A.Nonempty := by
    obtain ⟨e,u,p,w,l⟩ := h b le_rfl hb
    exact ⟨e,mem_filter.mpr ⟨List.mem_toFinset.mpr u,⟨p,w⟩,l⟩⟩
  obtain ⟨e,he,top⟩ := exists_max_image A jump ne
  obtain ⟨u,p,i,m,q⟩ := mem_filter.mp he
  have old := List.mem_toFinset.mp u
  refine ⟨e,old,p,i,m,q,?_⟩
  intro z l v
  obtain ⟨d,wd,hd,fd,y,my,wy⟩ := h z (p.1.2.le.trans l) v
  have up := hd.2
  have diff : y ≠ i := by
    rintro rfl
    have eq := one old wd q wy
    rw [eq] at l
    exact up.not_ge l
  refine ⟨d,wd,hd,?_,y,mem_erase.mpr ⟨diff,my⟩,wy⟩
  by_cases k : jump e = b+1
  · right
    rw [k,Nat.add_sub_cancel]
    intro earlier
    have v := top d (mem_filter.mpr ⟨List.mem_toFinset.mpr wd,⟨earlier,fd⟩,y,my,wy⟩)
    omega
  exact Or.inl (by simp [keep,k])

#print axioms greedy
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
