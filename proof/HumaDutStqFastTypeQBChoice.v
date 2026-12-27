From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore.
Import Bus LoadLogic Pack Select.

From Huma Require Import HumaDutStqWrite.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutStq.
From Huma Require Import HumaDutReadRoute.
From Huma Require Import HumaDutStqUpdate.
Import Stq StqWrite.

From Huma Require Import HumaDutReadRoute.

From Huma Require Import HumaDutStqFastTypeQBPayloadValid.

From Huma Require Import HumaDutStqStaRequest.

From Huma Require Import HumaDutStqFastTypeQBTarget.
Module StqFastTypeQBChoice.

Import StqStaRequest StqFastTypeQBTarget StqFastTypeQBPayloadValid.
Definition tag i := match i with 0=>Pin 236440 849 468 | 1=>Pin 236469 849 497 | _=>Pin 236498 849 526 end.
Definition selected st i := (grab st valid i 1 =? 1).
Definition source st q := available st q 21=true \/
 exists i,0<=i<3 /\ selected st i=true /\ word st (id (tag i))=q.
Definition choice x y c z u v :=
 drives x 1 (VExprCond c (RV.lit 1 1) u) /\ drives y 6 (VExprCond c (ref z) v).
Section Run.
Variables d st:State.
Hypothesis H:observed d st.
Definition carries u v :=
 exists e f,good d st 1 u (Z.b2z e) /\ good d st 6 v f /\ (e=true -> source st f).
Lemma pair k w c u v (x:bool) y z :
 drives k w (VExprCond c u v) -> 0<w -> good d st 1 c (Z.b2z x) ->
 good d st w u y -> good d st w v z -> good d st w (ref k) (if x then y else z).
Proof.
 intros T W [_ X] [Y U] [Z0 V].
 assert (M:0<=(if x then y else z)<2^w) by (destruct x;assumption).
 split;[exact M|]. apply (compute _ _ H _ _ _ _ _ _ T).
 apply resize_same;[exact W|exact M|].
 unfold ev. cbn [evalExpr]. fold (ev d st). rewrite U,V,X. destruct x;reflexivity.
Qed.
Lemma push x y c z u v b :
 choice x y c z u v -> good d st 1 c (Z.b2z b) -> at_pin z 6 ->
 (b=true -> source st (word st (id z))) -> carries u v -> carries (ref x) (ref y).
Proof.
 intros [D F] B S K (e&f&A&G&R). exists (if b then true else e),(if b then word st (id z) else f).
 split.
 - replace (Z.b2z (if b then true else e)) with (if b then 1 else Z.b2z e) by (destruct b;reflexivity).
   exact (pair _ _ _ _ _ b 1 _ D ltac:(lia) B ltac:(split;[lia|reflexivity]) A).
 - split;[exact (pair _ _ _ _ _ _ _ _ F ltac:(lia) B (full _ _ H _ 6 ltac:(lia) S) G)|].
   destruct b;auto.
Qed.
Lemma off : carries (RV.lit 1 0) (RV.lit 6 0).
Proof. exists false,0. repeat split;try lia;try discriminate;reflexivity. Qed.
Lemma read i : 0<=i<3 -> good d st 1 (StqUpdate.slice valid 3 i 1) (Z.b2z (selected st i)).
Proof.
 intros I. destruct (fragment _ _ H valid 3 i 1 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) (proj1 StqStaRequest.checked)) as [T V].
 change (0<=grab st valid i 1<2) in T.
 unfold selected. destruct (grab st valid i 1 =? 1) eqn:B;cbn [Z.b2z].
 - apply Z.eqb_eq in B. rewrite B in V. split;[lia|exact V].
 - apply Z.eqb_neq in B. replace (grab st valid i 1) with 0 in V by lia. split;[lia|exact V].
Qed.
Lemma aligned k r i :
 at_pin k 1 -> at_pin r 1 -> 0<=i<3 ->
 drives k 1 (VExprBinOp VBinLAnd (StqUpdate.slice valid 3 i 1) (ref r)) ->
 flag_of st k=true -> selected st i=true.
Proof.
 intros A B I D K. destruct (read _ I) as [_ V].
 pose proof (flagbit _ _ H r B) as Y. change (ev d st (ref r)=value 1 (Z.b2z (flag_of st r))) in Y.
 destruct (selected st i);[reflexivity|].
 assert (T:rd d st (id k)=value 1 0).
 { apply (compute _ _ H _ _ _ _ _ _ D). unfold ev,RV.resize,RV.cast. cbn [evalExpr].
   unfold ev in V,Y. rewrite V,Y. destruct (flag_of st r);reflexivity. }
 unfold flag_of,flag in K. rewrite (result _ _ H _ _ _ _ D T) in K. discriminate.
Qed.
Lemma enabled_bit k : at_pin k 1 -> good d st 1 (ref k) (Z.b2z (flag_of st k)).
Proof. intro B. split;[destruct (flag_of st k);cbn;lia|exact (flagbit _ _ H k B)]. Qed.
Lemma completed p :
 at_pin (address p) 6 -> at_pin (enabled p) 1 ->
 carries (ref (enabled p)) (ref (address p)) -> flag_of st (enabled p)=true ->
 source st (word st (id (address p))).
Proof.
 intros S T (e&f&[_ E]&[_ F]&K) V.
 pose proof (ReadRoute.bit_value d st _ e E) as A.
 change (flag_of st (enabled p)=e) in A. rewrite V in A.
 pose proof (proj2 (full d st H _ 6 ltac:(lia) S)) as Y. rewrite F in Y.
 change (value 6 f=value 6 (word st (id (address p)))) in Y.
 inversion Y. subst. auto.
Qed.
End Run.
End StqFastTypeQBChoice.
