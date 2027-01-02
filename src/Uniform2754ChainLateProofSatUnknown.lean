import Uniform2754ChainPrefixProofBadges
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
noncomputable section
open Contacts Paths Finset Batch
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

open Coarse (each)

def warm : Half := (4/2048,1/2048)

/-- Fill the first r slots from the marked rates, then with the ordinary
recent rate. Unused slots pay the fresh rate. -/
def fill (f : Half) (L : ℕ) (rates : List Half) : ℕ → List Half
  | 0 => List.replicate L f
  | r+1 => rates.headD (each 1) :: fill f (L-1) rates.tail r

theorem safeCons {p : Half} {l : List Half} (hp : 0 ≤ p) (hl : Safe l) :
    Safe (p :: l) := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl|h
  · exact hp
  exact hl _ h

theorem safeRep {p : Half} (hp : 0 ≤ p) (r : ℕ) : Safe (List.replicate r p) := by
  intro q hq
  rw [(List.mem_replicate.mp hq).2]
  exact hp

theorem safeApp {l r : List Half} (hl : Safe l) (hr : Safe r) : Safe (l ++ r) := by
  intro p hp
  exact (List.mem_append.mp hp).elim (hl _) (hr _)

theorem baseNN : 0 ≤ each 1 := by
  constructor <;> change (0:ℚ) ≤ (↑(1:ℕ) : ℚ)/2048 <;> norm_num
theorem warmLe : each 1 ≤ warm := by norm_num [each,warm,Prod.mk_le_mk]
theorem fullLe : warm ≤ each 4 := by norm_num [each,warm,Prod.mk_le_mk]

theorem headOK {l : List Half} (h : ∀ p ∈ l, each 1 ≤ p) :
    each 1 ≤ l.headD (each 1) ∧ ∀ p ∈ l.tail, each 1 ≤ p := by
  cases l with
  | nil => exact ⟨le_rfl,by simp⟩
  | cons a l => exact ⟨h a (by simp),fun p hp => h p (List.mem_cons_of_mem _ hp)⟩

theorem safeFill {f : Half} (hf : 0 ≤ f) {l : List Half} (h : ∀ p ∈ l, each 1 ≤ p)
    (L r : ℕ) : Safe (fill f L l r) := by
  induction r generalizing l L with
  | zero => exact safeRep hf _
  | succ r ih =>
    rw [fill]
    exact safeCons (baseNN.trans (headOK h).1) (ih (headOK h).2 _)

theorem fillMono {f : Half} (hf : 0 ≤ f) (le : f ≤ each 1)
    {l : List Half} (h : ∀ p ∈ l, each 1 ≤ p)
    {L r R : ℕ} (lo : r ≤ R) (hi : R ≤ L) :
    Below (fill f L l r) (fill f L l R) := by
  induction R generalizing l L r with
  | zero =>
    have : r = 0 := by omega
    subst r
    exact fun _ _ _ _ => le_rfl
  | succ R ih =>
    obtain ⟨a,b⟩ := headOK h
    cases r with
    | zero =>
      have eq : fill f L l 0 = f :: fill f (L-1) l.tail 0 := by
        cases L with
        | zero => omega
        | succ L => simp [fill,List.replicate_succ]
      rw [eq]
      conv_rhs => rw [fill]
      exact push hf (le.trans a) (safeRep hf _) (ih b (by omega) (by omega))
    | succ r =>
      conv_lhs => rw [fill]
      conv_rhs => rw [fill]
      exact push (baseNN.trans a) le_rfl (safeFill hf b _ _) (ih b (by omega) (by omega))

theorem fillNil (f : Half) (L r : ℕ) :
    fill f L [] r = List.replicate r (each 1) ++ List.replicate (L-r) f := by
  induction r generalizing L with
  | zero => simp [fill]
  | succ r ih =>
    rw [fill,List.replicate_succ]
    simp only [List.headD_nil,List.tail_nil,ih,List.cons_append]
    rw [show L-1-r=L-(r+1) by omega]

def fresh (u b : ℕ) : Half := (startRate u b,startRate u b)
theorem freshNN (u b : ℕ) : 0 ≤ fresh u b := by
  unfold fresh
  constructor <;> change (0:ℚ) ≤ startRate u b <;> unfold startRate <;> positivity
theorem freshLe {u b : ℕ} (hu : Width u) (hb : b < 11) : fresh u b ≤ each 1 := by
  have h := flatTop hu hb
  simpa [fresh,each,Prod.mk_le_mk] using And.intro h h

theorem coarseEq (n u b k r : ℕ) :
    Coarse.grid n u b k r = fill (fresh u b) (n-k) [each 4,each 4] r := by
  match r with
  | 0 => simp [Coarse.grid,fill,fresh]
  | 1 => simp [Coarse.grid,fill,fresh,List.replicate_succ]
  | r+2 =>
    rw [fill,fill]
    simp only [List.headD_cons,List.tail_cons,fillNil,Coarse.grid,fresh,
      show min 2 (r+2) = 2 by omega,show r+2-2=r by omega,
      show n-k-1-1-r=n-k-(r+2) by omega]
    simp [List.replicate_succ]

theorem poolLe {n u b k r : ℕ} (hu : Width u) (hb : b < 11) (hr : r ≤ n-k) :
    Below (Coarse.grid n u b k r) (Coarse.grid n u b k (n-k)) := by
  rw [coarseEq,coarseEq]
  exact fillMono (freshNN ..) (freshLe hu hb)
    (by simp [warmLe.trans fullLe]) hr le_rfl
end
noncomputable section
open Contacts Paths Finset Batch
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

open Coarse (each)

theorem restLe {f : Half} (hf : 0 ≤ f) {p : Half} (hp : 0 ≤ p) (le : p ≤ each 1)
    (a c t : ℕ) :
    Below (List.replicate a p ++ (List.replicate c (each 1) ++ List.replicate t f))
      (List.replicate (a+c) (each 1) ++ List.replicate t f) := by
  induction a with
  | zero => simp only [zero_add,List.replicate_zero,List.nil_append]; exact fun _ _ _ _ => le_rfl
  | succ a ih =>
    rw [Nat.succ_add,List.replicate_succ,List.cons_append,List.replicate_succ]
    exact push hp le (safeApp (safeRep hp _) (safeApp (safeRep baseNN _) (safeRep hf _))) ih

theorem twoLe {f : Half} (hf : 0 ≤ f) {p y z : Half}
    (hp : 0 ≤ p) (le : p ≤ each 1) (hy : 0 ≤ y) (ey : y ≤ each 4)
    (hz : 0 ≤ z) (ez : z ≤ warm) (a c L : ℕ) :
    Below (stack p y a ++ (stack (each 1) z c ++ List.replicate (L-(a+c)) f))
      (fill f L [each 4,warm] (a+c)) := by
  cases a with
  | zero =>
    cases c with
    | zero => simp only [stack,Nat.zero_add,List.nil_append,fill,Nat.sub_zero]; exact fun _ _ _ _ => le_rfl
    | succ c =>
      rw [Nat.zero_add]
      simp only [stack,List.nil_append,fill,List.headD_cons,List.tail_cons]
      refine push hz (ez.trans fullLe) (safeApp (safeRep baseNN _) (safeRep hf _)) ?_
      cases c with
      | zero =>
        simp only [List.replicate_zero,fill]
        exact fun _ _ _ _ => le_rfl
      | succ c =>
        rw [List.replicate_succ,fill]
        simp only [List.headD_cons,List.tail_cons,fillNil,show L-1-1-c=L-(c+1+1) by omega]
        exact push baseNN warmLe (safeApp (safeRep baseNN _) (safeRep hf _)) (fun _ _ _ _ => le_rfl)
  | succ a =>
    cases c with
    | zero =>
      simp only [stack,List.nil_append,Nat.add_zero,fill,List.headD_cons,List.tail_cons]
      refine push hy ey (safeApp (safeRep hp _) (safeRep hf _)) ?_
      cases a with
      | zero =>
        simp only [List.replicate_zero,fill]
        exact fun _ _ _ _ => le_rfl
      | succ a =>
        rw [List.replicate_succ,fill]
        simp only [List.headD_cons,List.tail_cons,fillNil,show L-1-1-a=L-(a+1+1) by omega]
        refine push hp (le.trans warmLe) (safeApp (safeRep hp _) (safeRep hf _)) ?_
        simpa using restLe hf hp le a 0 (L-(a+1+1))
    | succ c =>
      rw [show a+1+(c+1)=a+c+1+1 by omega]
      simp only [stack,List.cons_append,
        fill,List.headD_cons,List.tail_cons,fillNil,show L-1-1-(a+c)=L-(a+c+1+1) by omega]
      refine exchange (List.Perm.cons y List.perm_middle) ?_
      have s := safeApp (safeRep hp a) (safeApp (safeRep baseNN c) (safeRep hf (L-(a+c+1+1))))
      exact push hy ey (safeCons hz s) (push hz ez s (restLe hf hp le a c _))

theorem unknownLe {u b : ℕ} (hu : Width u) (hb : b < 11)
    (a c t v L r : ℕ) (lo : a+c ≤ r) (hi : r ≤ L) :
    Below (Fine.group 2 t a ++ (Fine.group 3 v c ++ List.replicate (L-(a+c)) (fresh u b)))
      (fill (fresh u b) L [each 4,warm] r) := by
  have e (t : ℕ) : Fine.quoteRate 3 t 1 = each 1 := by norm_num [Fine.quoteRate,each]
  unfold Fine.group
  rw [e]
  have h := twoLe (freshNN u b) (p:=Fine.quoteRate 2 t 1)
    (y:=Fine.quoteRate 2 t (budget t)) (z:=Fine.quoteRate 3 v (budget v))
    (by constructor <;> norm_num [Fine.quoteRate,Prod.le_def])
    (by norm_num [Fine.quoteRate,each,Prod.mk_le_mk])
    (by unfold budget;split_ifs <;> constructor <;> norm_num [Fine.quoteRate,Prod.le_def])
    (by unfold budget;split_ifs <;> norm_num [Fine.quoteRate,each,Prod.mk_le_mk])
    (by unfold budget;split_ifs <;> constructor <;> norm_num [Fine.quoteRate,Prod.le_def])
    (by unfold budget;split_ifs <;> norm_num [Fine.quoteRate,warm,Prod.mk_le_mk])
    a c L
  intro F pos x y
  exact (h F pos x y).trans (fillMono (freshNN u b) (freshLe hu hb)
    (by simp [warmLe,warmLe.trans fullLe]) lo hi F pos x y)


theorem ageTwoLe {u b : ℕ} (hu : Width u) (hb : b < 11)
    (c v L r : ℕ) (lo : c ≤ r) (hi : r ≤ L) :
    Below (Fine.group 3 v c ++ List.replicate (L-c) (fresh u b))
      (fill (fresh u b) L [warm] r) := by
  have h : Below (Fine.group 3 v c ++ List.replicate (L-c) (fresh u b))
      (fill (fresh u b) L [warm] c) := by
    cases c with
    | zero =>
      simp only [Fine.group,stack,List.nil_append,fill,Nat.sub_zero]
      exact fun _ _ _ _ => le_rfl
    | succ c =>
      have e : Fine.quoteRate 3 v 1 = each 1 := by norm_num [Fine.quoteRate,each]
      simp only [Fine.group,stack,e,List.cons_append,fill,List.headD_cons,List.tail_cons,
        fillNil,show L-1-c=L-(c+1) by omega]
      refine push ?_ ?_ (safeApp (safeRep baseNN _) (safeRep (freshNN _ _) _)) (fun _ _ _ _ => le_rfl)
      · unfold budget; split_ifs <;> constructor <;> norm_num [Fine.quoteRate,Prod.le_def]
      unfold budget; split_ifs <;> norm_num [Fine.quoteRate,warm,Prod.mk_le_mk]
  intro F pos x y
  exact (h F pos x y).trans (fillMono (freshNN u b) (freshLe hu hb)
    (by simp [warmLe]) lo hi F pos x y)
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
