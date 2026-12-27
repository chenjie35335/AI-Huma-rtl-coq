From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
Import ReadZero.

From Huma Require Import HumaDutStqFastTypeQBDReady.

From Huma Require Import HumaDutLoadCore.
Import LoadLogic ReadZero StqFastTypeQBDReady.
From Huma Require Import HumaDutBus.
Import Bus.

From Huma Require Import HumaDutStqFastTypeQBWakeDemand HumaDutStqFastTypeQBWakeOlder.
From Huma Require Import HumaDutStqFastTypeQBWakeConflict HumaDutNpcDeepLdIqWakeRules.
Module NpcDeepLdIqWakeConflict.
Import StqFastTypeQBWakeDemand StqFastTypeQBWakeOlder StqFastTypeQBWakeConflict NpcDeepLdIqWakeRules.
Definition forest:=[Leaf z z 0;
(Leaf (L 222703 107 165) (L 222702 2 591) 0);
(Merge (L 222735 114 7) (Leaf (L 222727 107 168) (L 222726 2 809) 0) (Leaf (L 222734 107 244) (L 222733 2 810) 1));
(Merge (L 222778 117 623) (Merge (L 222769 114 10) (Leaf (L 222761 107 171) (L 222760 2 1033) 0) (Leaf (L 222768 107 247) (L 222767 2 1034) 1)) (Leaf (L 222777 107 278) (L 222776 2 1035) 2));
(Merge (L 222832 120 359) (Merge (L 222822 117 626) (Merge (L 222813 114 13) (Leaf (L 222805 107 174) (L 222802 2 1263) 0) (Leaf (L 222811 107 250) (L 222810 2 1264) 1)) (Leaf (L 222821 107 281) (L 222820 2 1265) 2)) (Leaf (L 222831 107 309) (L 222830 2 1266) 3));
(Merge (L 222896 123 651) (Merge (L 222886 120 362) (Merge (L 222876 117 629) (Merge (L 222866 114 16) (Leaf (L 222858 107 177) (L 222857 3 99) 0) (Leaf (L 222865 107 253) (L 222864 3 100) 1)) (Leaf (L 222875 107 284) (L 222874 3 101) 2)) (Leaf (L 222885 107 312) (L 222884 3 102) 3)) (Leaf (L 222895 107 337) (L 222894 3 103) 4));
(Merge (L 222970 129 105) (Merge (L 222960 123 654) (Merge (L 222950 120 365) (Merge (L 222940 117 632) (Merge (L 222930 114 19) (Leaf (L 222922 107 180) (L 222921 3 341) 0) (Leaf (L 222929 107 256) (L 222928 3 342) 1)) (Leaf (L 222939 107 287) (L 222938 3 343) 2)) (Leaf (L 222949 107 315) (L 222948 3 344) 3)) (Leaf (L 222959 107 340) (L 222958 3 345) 4)) (Leaf (L 222969 107 362) (L 222968 3 346) 5));
(Merge (L 223053 130 539) (Merge (L 223043 129 108) (Merge (L 223033 123 657) (Merge (L 223024 120 368) (Merge (L 223014 117 635) (Merge (L 223004 114 22) (Leaf (L 222996 107 183) (L 222995 3 587) 0) (Leaf (L 223003 107 259) (L 223002 3 588) 1)) (Leaf (L 223013 107 290) (L 223011 3 589) 2)) (Leaf (L 223022 107 318) (L 223021 3 590) 3)) (Leaf (L 223032 107 343) (L 223031 3 591) 4)) (Leaf (L 223042 107 365) (L 223041 3 592) 5)) (Leaf (L 223052 107 384) (L 223051 3 593) 6))].
Definition row b:=nth b forest (Leaf z z 0).
From Huma Require HumaDutResultCheck.
Local Definition port l:=HumaDutResult.Result.P (id l) (ReadZero.page l) (idx l).
Local Fixpoint test f a x:=match x with
| Leaf k cmp n=>HumaDutResultCheck.ResultCheck.atw_b f (port (dest n)) 1 &&
  HumaDutResultCheck.ResultCheck.atw_b f (port (dst n)) 7 &&
  HumaDutResultCheck.ResultCheck.drives_b f (port cmp) 1 (VExprBinOp VBinEq (op a) (op (dst n))) &&
  HumaDutResultCheck.ResultCheck.drives_b f (port k) 1 (la (op (dest n)) (op cmp))
| Merge k l r=>HumaDutResultCheck.ResultCheck.drives_b f (port k) 1 (VExprBinOp VBinLOr (op (root l)) (op (root r))) && test f a l && test f a r
end.
Local Lemma sound m a x:test (HumaDutResultCheck.ResultCheck.cache m) a x=true -> wired a x.
Proof.
 induction x as [k c n|k l IH r JH];cbn [wired test];rewrite !andb_true_iff.
 - intros [[[D E] C] K]. exact (conj (HumaDutResultCheck.ResultCheck.atw_ok _ _ _ D) (conj (HumaDutResultCheck.ResultCheck.atw_ok _ _ _ E)
  (conj (HumaDutResultCheck.ResultCheck.drives_ok _ _ _ _ C) (HumaDutResultCheck.ResultCheck.drives_ok _ _ _ _ K)))).
 - intros [[K L] R]. exact (conj (HumaDutResultCheck.ResultCheck.drives_ok _ _ _ _ K) (conj (IH L) (JH R))).
Qed.
Local Definition mask := Eval vm_compute in map (fun n => existsb (Nat.eqb n) [2;3;102;103;107;114;117;120;123;129;130;848]%nat) (seq 0 851).
Local Lemma certificate : let f:=HumaDutResultCheck.ResultCheck.cache mask in
 forallb (fun b=>test f (key_ (entry false b)) (row b)) (seq 1 7)=true.
Proof. vm_compute. reflexivity. Qed.
Lemma checked b : (0<b<8)%nat -> wired (key_ (entry false b)) (row b) /\ raw (entry false b)=Some (root (row b)).
Proof.
 intro B. split.
 - apply (sound mask). pose proof certificate as C. cbv zeta in C.
   rewrite forallb_forall in C. apply C. apply in_seq. lia.
 - do 8 (destruct b;[first [reflexivity|lia]|]);lia.
Qed.
Lemma included b m : (m<b<8)%nat -> has (row b) m=true.
Proof. intro I. do 8 (destruct b;[do 7 (destruct m;[first [reflexivity|lia]|]);lia|]);lia. Qed.

Theorem collision d st u b m :
 observed d st -> (m<b<8)%nat -> old st (entry u b)=false ->
 flag st (id (dest m))=true ->
 word st (source u b)<>word st (235505+35*Z.of_nat m).
Proof.
 intros H I. destruct u;[exact (StqFastTypeQBWakeConflict.collision _ _ _ _ H I)|]. intros O G V. destruct (pins false b (proj2 I)) as (_&_&E&_&_&A&_).
 destruct (checked b ltac:(lia)) as [X Y].
 assert (W:id (dst m)=235505+35*Z.of_nat m) by (do 7 (destruct m;[reflexivity|]);lia).
 rewrite <-W,<-E in V. unfold old in O. rewrite Y,(fire _ _ _ _ _ H A X (included _ _ I) G V) in O. discriminate.
Qed.
End NpcDeepLdIqWakeConflict.
