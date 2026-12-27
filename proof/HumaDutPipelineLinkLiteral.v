From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutBus.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutLoadCore HumaDutReadZero.
Import Bus LoadLogic ReadZero.

From Huma Require Import HumaDutPc.

From Huma Require Import HumaDutMatchFtqLogic.

From Huma Require Import HumaDutCsrPathFlow HumaDutCsrPathDispatch.
Module PipelineLinkLiteral.
Import CsrPathDispatch CsrPathFlow.
Definition compact i:=L (235516+35*Z.of_nat i) 848 (875+35*i).
Lemma wiring i : (i<8)%nat -> atwidth (compact i) 1 /\
 drives (other (pins i)) 32 (VExprCond (op (compact i)) (RV.lit 32 2) (RV.lit 32 4)).
Proof. intro I. do 8 (destruct i;[vm_compute;repeat split;reflexivity|]);lia. Qed.
Lemma finish d st i : observed d st -> (i<8)%nat -> PhysicalGuard.read d st (id (lane (pins i))) true ->
 word st (id (send (pins i)))=(if flag st (id (compact i)) then 2 else 4).
Proof.
 intros H I M. destruct (certify _ I) as (_&_&_&_&D&E&_&Z0&_).
 destruct (wiring _ I) as [T W].
 pose proof (LoadLogic.mux _ _ H _ _ _ 32 _ (RV.lit 32 2) (RV.lit 32 4) _ 2 4 W
    ltac:(lia) (tap_bit _ _ H _ _ _ T) ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as S.
 exact (MatchFtqBus.same _ _ _ _ _ (LoadLogic.mux _ _ H _ _ _ 32 _ _ _ _ _ _ Z0
   ltac:(lia) M S (PhysicalPc.get _ _ H _ _ _ _ E))).
Qed.
Lemma select d st i : observed d st -> (i<8)%nat ->
 (word st (ren Kind i)=1 \/ word st (ren Kind i)=2) ->
 word st (id (send (pins i)))=(if flag st (id (compact i)) then 2 else 4).
Proof.
 intros H I X.
 destruct (certify _ I) as (W&A&B&C&_).
 pose proof (proj2 (PhysicalPc.get d st H _ _ _ _ W)) as R.
 change (rd d st (ren Kind i)=NativeStore.value 5 (word st (ren Kind i))) in R.
 set (p:=pins i) in *. fold p in C.
 assert (J:PhysicalGuard.read d st (id (jump p)) (word st (ren Kind i)=?2)).
 { apply (compute _ _ H _ _ _ _ _ _ A). unfold ev,op,node,RV.resize,RV.cast.
   cbn [evalExpr sfbits]. unfold rd in R. change (id (ty i)) with (ren Kind i). rewrite R. destruct X as [X|X];now rewrite X. }
 assert (K:PhysicalGuard.read d st (id (branch p)) (word st (ren Kind i)=?1)).
 { apply (compute _ _ H _ _ _ _ _ _ B). unfold ev,op,node,RV.resize,RV.cast.
   cbn [evalExpr sfbits]. unfold rd in R. change (id (ty i)) with (ren Kind i). rewrite R. destruct X as [X|X];now rewrite X. }
 assert (M:PhysicalGuard.read d st (id (lane p)) true).
 { apply (compute _ _ H _ _ _ _ _ _ C). unfold ev,join,op,node,RV.resize,RV.cast.
   cbn [evalExpr sfbits]. unfold PhysicalGuard.read in J,K. unfold rd in J,K. rewrite J,K. destruct X as [X|X];now rewrite X. }
 exact (finish d st i H I M).
Qed.
End PipelineLinkLiteral.
