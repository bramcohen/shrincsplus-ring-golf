import Uniform2754OutsideTripleRepairProbe
namespace Short2755.Primary.RootGame.Alias29.Reentry.Ordinary2754.Triple.Repair
noncomputable section
set_option maxHeartbeats 15000000
set_option maxRecDepth 25000
section
open Finset
open scoped Classical
def scale : ℕ := 2^48

def fee (s : Bool) : ℕ → ℕ
  | 0 => if s then 0 else 190651296916
  | 1 => if s then 94234545142 else 225165757117
  | 2 => if s then 145435161934 else 279349785746
  | 3 => if s then 228683077374 else 366017818332
  | 4 => if s then 306509743111 else 489033286170
  | 5 => if s then 495071957140 else 685959471791
  | 6 => if s then 812592498743 else 996105737650
  | 7 => if s then 644786757383 else 1243663273513
  | 8 => if s then 947608030959 else 1610630311170
  | 9 => if s then 1538627998268 else 2209055982109
  | 10 => if s then 2220024898077 else 3099811214158
  | 11 => if s then 3565926888759 else 4537833527612
  | 12 => if s then 5897831613844 else 6773790544007
  | 13 => if s then 2785866148740 else 7778001043554
  | 14 => if s then 4178164207531 else 9274687391835
  | 15 => if s then 6274797084533 else 11584459381276
  | 16 => if s then 8343671999039 else 14834162047731
  | 17 => if s then 12826383248417 else 19827096486491
  | 18 => if s then 20560148663499 else 27796184931013
  | 19 => if s then 25915054933407 else 38296309736370
  | 20 => if s then 40516341984000 else 54395926763520
  | 21 => if s then 64965759467520 else 80364007587840
  | 22 => if s then 99523787489280 else 120727504158720
  | 23 => if s then 160803575562240 else 189665755791360
  | _ => scale

def active (b : ℕ) (s : Bool) (e : Token) :=
  Hits b e ∧ (s=false ∨ ¬Hits (b-1) e)
instance (b : ℕ) (s : Bool) (e : Token) : Decidable (active b s e) := by unfold active; infer_instance

def keep (b : ℕ) (e : Token) := decide (jump e = b+1)

def due (b : ℕ) (s : Bool) (e : Token) : ℕ :=
  if active b s e then fee (keep b e) (jump e) else 0

theorem done (s : Bool) {b : ℕ} (h : 24 ≤ b) : fee s b = scale := by
  obtain ⟨m,e⟩ := Nat.exists_eq_add_of_le h
  rw [e,Nat.add_comm 24]
  rfl

def step (b : ℕ) (s : Bool) :=
  30 * (tokens.map (due b s)).sum ≤ 2048 * fee s b
instance (b : ℕ) (s : Bool) : Decidable (step b s) := by unfold step;infer_instance

theorem table : ∀ b : Fin 24, ∀ s : Bool, step b.val s := by decide +kernel
theorem initial : 1000000 * fee false 0 ≤ 678 * scale := by decide +kernel

#print axioms table
#print axioms initial
end

open Finset Contacts Batch _root_.Short2755.Primary.RootGame.Alias29.Geometry
open _root_.Alias29.Digest (Ticket)
open scoped Classical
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
