import Uniform2754OutsideTripleAheadFrame
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Ahead
open Finset Contacts Batch Repair Function
open _root_.Short2755.Primary.RootGame.Alias29.Geometry (size size_add size_succ size_pos size_mono)
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000
set_option maxRecDepth 22000
variable {k : Fin 3} {t d j c n : ℕ} {r x : Ticket} {y z : ℤ} {e : Token}

theorem separate (ld : 1 ≤ d) (hd : d+c ≤ 8) (eq : j=t+d)
    (lo : size d ≤ y) (hi : y < 2*size d)
    (src : (firstFrame k r t).atSite d (firstFrame k r j).site y)
    (tok : e ∈ tokens) (hit : At k t r e x)
    (age : c ≤ 1) (later : (firstFrame k r j).marker (solo k x) (j+1) c z ()) :
    (y=size d ∧ 768 ≤ lower e) ∨ (y+1=2*size d ∧ reach e ≤ 256) := by
  have atLater : (firstFrame k r j).atSite c ((Event.path k x).site (t+1+(d+c))) (1024+z) := by
    rw [show t+1+(d+c) = j+1+c by omega]
    exact later.2.2
  obtain ⟨w,l,h,left,right,site⟩ := translated age src atLater later.1 later.2.1 lo hi
  obtain ⟨a,b⟩ := (mem_tokens _).mp tok
  have mark : (firstFrame k r t).marker (solo k x) (t+1) e.1 e.2 () :=
    ⟨by omega,by unfold size;exact_mod_cast b,hit.2.2⟩
  rcases Overlap.collides (d:=d+c) (by omega) (by omega) (by omega) mark l h site with
    ⟨u,v,q⟩|⟨u,q,v⟩
  · refine Or.inl ⟨left q,?_⟩
    unfold lower
    rw [u,v,sub_mul,one_mul,mul_assoc,←size_add,show d+c+(9-(d+c))=9 by omega]
    have cap := size_mono (show 9-(d+c) ≤ 8 by omega)
    change size (9-(d+c)) ≤ 256 at cap
    change 768 ≤ 2*512-size (9-(d+c))
    omega
  · refine Or.inr ⟨right q,?_⟩
    unfold reach
    rw [u]
    have cap := size_mono (show 8-(d+c) ≤ 7 by omega)
    change size (8-(d+c)) ≤ 128 at cap
    norm_num
    omega

theorem assignedMark {i : Fin n} {v : Names n} (hi : i ∈ Prefix.named v)
    (a : assigned k j r v i x) :
    ∃ c z, c ≤ 1 ∧ (firstFrame k r j).marker (solo k x) (j+1) c z () := by
  obtain ⟨b,_,rfl⟩ := mem_image.mp hi
  fin_cases b
  · exact ⟨_,_,(shapes v.1).1,a.1 rfl⟩
  · exact ⟨1,1,le_rfl,a.2.1 rfl⟩
  exact ⟨_,_,(shapes v.1).2.1,a.2.2 rfl⟩

#print axioms separate
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Window.Ahead
