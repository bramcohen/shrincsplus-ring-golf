import Uniform2754OutsideTripleEdgeExclude
import Uniform2754OutsideTripleMajorSpread
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
open Finset Contacts Batch Repair _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 16000

variable {n : ℕ} {k : Fin 3} {r : Ticket} {a : Bucket n}
def skip (b : ℕ) (e : Token) := (lower e).toNat-b
def nextPos (e : Token) := min 1024 (reach e)

inductive Chain (k : Fin 3) (r : Ticket) (a : Bucket n) : Finset (Fin n) → ℕ → ℕ → Prop where
  | finish {S b g} : 1024-b ≤ 31 → 1024-b ≤ g → Chain k r a S b g
  | step {S b g e i} : e ∈ tokens → 4 ≤ e.1 → b < nextPos e → skip b e ≤ 31 →
      skip b e ≤ g → i ∈ S → At k 0 r e (a i) →
      Chain k r a (S.erase i) (nextPos e) (g-skip b e) → Chain k r a S b g

def spotted (k : Fin 3) (r : Ticket) (a : Bucket n) (S : Finset (Fin n)) (z : ℤ) :=
  ∃ e ∈ tokens, z < (reach e : ℤ) ∧ lower e ≤ z ∧ ∃ i ∈ S, At k 0 r e (a i)

theorem physicalScan (S : Finset (Fin n)) (b g : ℕ) (hb : b ≤ 1024)
    (lim : ((Ico (b:ℤ) 1024).filter (fun z => ¬spotted k r a S z)).card ≤ g)
    (run : ∀ l : ℤ, b ≤ l → l+32 ≤ 1024 → ∃ z, l ≤ z ∧ z < l+32 ∧ spotted k r a S z) :
    Chain k r a S b g := by
  suffices ∀ m : ℕ, 1024 ≤ b+m → Chain k r a S b g from this 1024 (by omega)
  intro m
  induction m generalizing b g S with
  | zero => intro h; exact .finish (by omega) (by omega)
  | succ m ih =>
    intro h
    let D := (Ico (b:ℤ) 1024).filter (spotted k r a S)
    by_cases ne : D.Nonempty
    · obtain ⟨z,hz,minz⟩ := exists_min_image D id ne
      obtain ⟨u,e,v,top,low,i,w,hit⟩ := mem_filter.mp hz
      obtain ⟨lo,hi⟩ := mem_Ico.mp u
      have least (y : ℤ) (l : b ≤ y) (h : y < z) : ¬spotted k r a S y :=
        fun yes => h.not_ge (minz y (mem_filter.mpr ⟨mem_Ico.mpr ⟨l,h.trans hi⟩,yes⟩))
      have short : z ≤ b+31 := by
        by_contra! h
        obtain ⟨y,l,t,p⟩ := run b le_rfl (by omega)
        exact least y l (by omega) p
      have age := hit.2.1
      have kk := k.isLt
      have gt : b < nextPos e := by unfold nextPos;omega
      have cap : nextPos e ≤ 1024 := min_le_left _ _
      have bounded : nextPos e ≤ reach e := min_le_right _ _
      have free (y : ℤ) (l : nextPos e ≤ y) (uy : y < 1024) (p : spotted k r a S y) :
          spotted k r a (S.erase i) y := by
        obtain ⟨e',v',t',l',i',w',hit'⟩ := p
        have diff : i' ≠ i := by
          rintro rfl
          have eq := Repair.one v v' hit hit'
          rw [←eq] at t'
          unfold nextPos at l
          omega
        exact ⟨e',v',t',l',i',mem_erase.mpr ⟨diff,w'⟩,hit'⟩
      let F := (Ico (nextPos e:ℤ) 1024).filter (fun y => ¬spotted k r a (S.erase i) y)
      have tot : ((Ico (b:ℤ) z) ∪ F).card ≤ g := by
        apply le_trans _ lim
        apply card_le_card
        intro y hy
        rcases mem_union.mp hy with h|h
        · obtain ⟨l,t⟩ := mem_Ico.mp h
          exact mem_filter.mpr ⟨mem_Ico.mpr ⟨l,t.trans hi⟩,least _ l t⟩
        obtain ⟨v,miss⟩ := mem_filter.mp h
        obtain ⟨l,t⟩ := mem_Ico.mp v
        exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,t⟩,fun p => miss (free y l t p)⟩
      have dis : Disjoint (Ico (b:ℤ) z) F := by
        apply disjoint_left.mpr
        intro y h1 h2
        have x := (mem_Ico.mp h1).2
        have y' := (mem_Ico.mp (mem_filter.mp h2).1).1
        unfold nextPos at y'
        omega
      rw [card_union_of_disjoint dis,Int.card_Ico] at tot
      have cost : skip b e ≤ (z-b).toNat := by unfold skip; omega
      refine .step v (by omega) gt (by omega) (by omega) w hit
        (ih _ _ _ cap (show F.card ≤ g-skip b e by omega) ?_ (by omega))
      intro l hl th
      obtain ⟨y,l',t',p⟩ := run l (by omega) th
      exact ⟨y,l',t',free y (by omega) (by omega) p⟩
    have full : (Ico (b:ℤ) 1024).card ≤ g := by
      apply le_trans _ lim
      exact card_le_card fun z hz => mem_filter.mpr ⟨hz, fun p =>
        ne ⟨z, mem_filter.mpr ⟨hz,p⟩⟩⟩
    rw [Int.card_Ico] at full
    refine .finish ?_ (by omega)
    by_contra! h
    obtain ⟨y,l,t,p⟩ := run b le_rfl (by omega)
    exact ne ⟨y,mem_filter.mpr ⟨mem_Ico.mpr ⟨l,by omega⟩,p⟩⟩


theorem physical (d : deepAt 0 k n a r) (hn : n ≤ 28) :
    Chain k r a univ 0 (Wave.window n (cap n) 35 1024) := by
  let p := Event.tapes k a
  let f := firstFrame k r 0
  have hit (z : ℤ) (e : f.blocked p 1 10 z) : spotted k r a univ z := by
    obtain ⟨i,ii,x,v,mk,cv⟩ := e
    have age := originAge mk
    have nonneg := mk.1
    have lim := mk.2.1
    unfold size at lim
    have eq := Int.toNat_of_nonneg nonneg
    rw [FrameOf.covers,show 10-i-1=9-i by omega] at cv
    refine ⟨(i,x.toNat),(mem_tokens _).mpr ⟨ii,?_⟩,?_,?_,v,mem_univ _,by dsimp;omega,age,?_⟩
    · change x.toNat ≤ 2^i
      exact_mod_cast (eq.le.trans lim)
    · simpa only [reach,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,
        Nat.cast_pow,size,eq] using cv.2
    · simpa only [lower,eq] using cv.1
    dsimp only; rw [eq]; exact mk.2.2
  have lim := (forecast n (needTriple k a r d) hn).limits
  apply physicalScan _ _ _ (by decide)
  · apply Wave.vacancies (p:=p) (f:=f) (l:=0) (h:=10) (t:=1) (Fintype.card_fin n).le lim
      (by decide) (by decide) (by decide)
    · simpa using (filter_subset (fun z => ¬spotted k r a univ z) (Ico (0:ℤ) 1024))
    intro z hz
    obtain ⟨hd,hn⟩ := mem_filter.mp hz
    obtain ⟨s,t⟩ := mem_Ico.mp hd
    exact (firstCone k a r d 10 (by decide) z s t).resolve_left (fun e => hn (hit _ e))
  intro l hl th
  by_contra bad
  apply earlyRun d hn (by omega) th
  intro z zl zu
  exact (firstCone k a r d 10 (by decide) z (by omega) (show z<1024 by omega)).resolve_left
    (fun e => bad ⟨z,zl,zu,hit _ e⟩)

#print axioms physical
end
end Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Edge
