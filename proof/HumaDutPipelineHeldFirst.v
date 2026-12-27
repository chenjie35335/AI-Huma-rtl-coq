From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative.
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

From Huma Require Import HumaDutLoadCore HumaDutReadRoute HumaDutCsrIrq.
Import LoadLogic ReadZero.
From Huma Require Import HumaDutGuard.

From Huma Require Import HumaDutStqFastTypeQBWakeOlder HumaDutRobDoneTally HumaDutRobDoneEnqueue.
From Huma Require Import HumaDutStqFastTypeQBWakeWrite HumaDutStqFastTypeQBWakeDemand
 HumaDutNpcDeepLdIqWakeConflict HumaDutNpcDeepLdIqWakeRules.
Module PipelineHeldFirst.
Import StqFastTypeQBWakeOlder StqFastTypeQBWakeWrite.
Lemma disabled d st m :
 observed d st -> (m<7)%nat -> RobTally.offer st m=false ->
 flag st (id (dest m))=false.
Proof.
 intros H M T.
 destruct (wires _ M) as (A&B&C&D&F&G&J&W&X&Y&Z&Q&S0).
 set (x:=row_ m) in *.
 pose proof (RobTally.offered _ _ H m ltac:(lia)) as O. rewrite T in O.
 pose proof (tap_bit _ _ H _ _ _ D) as P.
 assert (R:PhysicalGuard.read d st (id (ok x)) false).
 { apply (compute _ _ H _ _ _ _ _ _ W). unfold ev,RV.resize,RV.cast,op,node,la. cbn [evalExpr].
   unfold ev in O. cbn [evalExpr] in O. unfold PhysicalGuard.read in P. rewrite O,P. destruct (flag st (id (permit x)));reflexivity. }
 pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ Z R (tap_bit _ _ H _ _ _ (width_of _ _ _ Y))) as V.
 exact (ReadRoute.bit_value _ _ _ _ (CsrIrq.land _ _ H _ _ _ _ _ _ _ S0 V (tap_bit _ _ H _ _ _ (width_of _ _ _ Q)))).
Qed.
Fixpoint under b x:=match x with Leaf _ _ m => Nat.ltb m b | Merge _ l r=>under b l && under b r end.
Lemma lower d st a b x :
 observed d st -> wired a x -> under b x=true -> (b<8)%nat -> RobTally.tally (RobTally.offer st) b=0 ->
 flag st (id (root x))=false.
Proof.
 intros H. induction x as [k c n|k l IH r IR];cbn [wired under root].
 - intros (B&D&C&F) N I U. apply Nat.ltb_lt in N.
   assert (X:RobTally.offer st n=false).
   { clear -N U. induction b as [|b IH];[lia|]. cbn [RobTally.tally] in U.
     pose proof (RobTally.range (RobTally.offer st) b).
     destruct (RobTally.offer st b) eqn:E;[cbn [Z.b2z] in U;lia|].
     destruct (Nat.eq_dec n b) as [->|];[exact E|apply IH;cbn [Z.b2z] in U;lia]. }
   pose proof (CsrIrq.land _ _ H _ _ _ _ _ _ _ F (tap_bit _ _ H _ _ _ B) (tap_bit _ _ H _ _ _ (width_of _ _ _ C))) as V.
   rewrite (ReadRoute.bit_value _ _ _ _ V),(disabled d st n H ltac:(lia) X). reflexivity.
 - intros (B&C&D) P I U. apply andb_true_iff in P as [A F].
   pose proof (CsrIrq.lor _ _ H _ _ _ _ _ _ _ B (tap_bit _ _ H _ _ _ (sized _ _ C)) (tap_bit _ _ H _ _ _ (sized _ _ D))) as V.
   now rewrite (ReadRoute.bit_value _ _ _ _ V),(IH C A I U),(IR D F I U).
Qed.
Lemma first d st b m : observed d st -> RobEnqueue.active st m -> RobEnqueue.rank st m=0 ->
 StqFastTypeQBWakeDemand.old st (NpcDeepLdIqWakeRules.entry b m)=false.
Proof.
 intros H A K. rewrite (RobEnqueue.rank_value _ _ H m A) in K. destruct A as [I _].
 destruct (Nat.eq_dec m O) as [->|U];[destruct b;reflexivity|].
 unfold StqFastTypeQBWakeDemand.old. destruct b.
 - destruct (checked m ltac:(lia)) as [X Y]. change (StqFastTypeQBWakeDemand.raw (NpcDeepLdIqWakeRules.entry true m) = Some (root (row m))) in Y.
   rewrite Y. refine (lower _ _ _ m _ H X _ I K). do 8 (destruct m;[first [reflexivity|lia]|]);lia.
 - destruct (NpcDeepLdIqWakeConflict.checked m ltac:(lia)) as [X Y].
   rewrite Y. refine (lower _ _ _ m _ H X _ I K). do 8 (destruct m;[first [reflexivity|lia]|]);lia.
Qed.
End PipelineHeldFirst.
