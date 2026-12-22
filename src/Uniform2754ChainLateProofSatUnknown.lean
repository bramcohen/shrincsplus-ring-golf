import Uniform2754ChainLateProofSatGrid
namespace Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
open Contacts Paths Finset Batch
noncomputable section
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

#print axioms unknownLe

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

#print axioms ageTwoLe
end
end Short2755.Primary.RootGame.Alias29.Reentry.Paired.Forest.Single.Prefix.Mixed.Kernel.Sat
