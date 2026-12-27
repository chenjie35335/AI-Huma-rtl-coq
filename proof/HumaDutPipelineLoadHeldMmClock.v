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

From Huma Require Import HumaNative HumaDutBus HumaDutPack HumaDutLdOwnerPins HumaDutExLoadAgPins
 HumaDutExLoadArray.
Import ReadZero Bus Pack LdOwnerPins ExLoadAgPins.
Local Opaque ExLoadAgPins.route LdOwnerPins.route ExLoadArray.base.
From Huma Require Import HumaDutNpcDeepLdWires HumaDutNpcDeepLdEval HumaDutNpcBankCheck.

From Huma Require Import HumaDutPc.
From Huma Require Import HumaDutExLoadBank HumaDutReadBank HumaDutNpcDeepLdIqLsuResult.

From Huma Require Import HumaDutNpcDeepLdIqLsuDataPins HumaDutNpcDeepLdIqLsuDataGate HumaDutExLoadMux.
From Huma Require Import HumaDutNpcDeepLdIqLsuBank HumaDutNpcDeepLdEligible HumaDutPipelineLoadWordMux
 HumaDutGuard HumaDutLoadCore HumaDutNpcDeepLdKeep HumaDutLdOwnerRead.
From Huma Require Import HumaDutNpcDeepLdResponse HumaDutNpcDeepLdMask HumaDutNpcDeepLdWrite
 HumaDutNpcDeepLdIqLsuClean HumaDutPipelineLoadChannel HumaDutExLoadQueue
 HumaDutTrace HumaDutWbRobRetained HumaDutExLoadAgIssue HumaDutExLoadLast.
From Huma Require Import HumaDutNpcDeepLdIqS2Record HumaDutInput HumaDutRetire HumaDutMatchDecodeBus
 HumaDutExLoadResponse HumaDutReadRoute HumaDutPipelineLoadDevicePort HumaDutNpcDeepLdWindow HumaDutNpcDeepLdState.
Module PipelineLoadHeldMmClock.
From Huma Require Import HumaDutEdge.
Import LoadLogic ExLoadMux NpcDeepLdIqS2Record.
Definition mm268370:=R (L 268370 871 1107) (L 271546 874 294) (L 280348 16 896) (L 280349 67 411) (L 280355 102 720) (L 367378 2 505).
Definition mm268369:=R (L 268369 871 1106) (L 271547 874 295) (L 280350 16 155) (L 280351 67 102) (L 280356 102 488) (L 367379 2 506).
Definition mm271546:=R (L 271546 874 294) (L 280527 743 259) (L 280442 744 532) (L 280443 750 19) (L 280457 754 162) (L 367446 2 573).
Definition mm271547:=R (L 271547 874 295) (L 280530 743 260) (L 280448 744 533) (L 280449 750 20) (L 280460 754 163) (L 367449 2 576).
Lemma checked: ok mm268370 32 /\ ok mm268369 1 /\ ok mm271546 32 /\ ok mm271547 1.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Theorem stages init env s p:DutTrace.legal init env s (S(S p)) ->
 flag (fst(s(S(S p)))) 268369=true ->
 flag (fst(s p)) 280530=true /\ word (fst(s(S(S p)))) 268370=word (fst(s p)) 280527.
Proof.
 intros T. destruct checked as [A[B[C D]]].
 pose proof (DutEdge.previous _ _ _ _ T) as U.
 pose proof (transfer _ _ _ _ _ 32 T ltac:(lia) A) as X.
 pose proof (transfer _ _ _ _ _ 1 T ltac:(lia) B) as Y.
 pose proof (transfer _ _ _ _ _ 32 U ltac:(lia) C) as V.
 pose proof (transfer _ _ _ _ _ 1 U ltac:(lia) D) as W.
 cbv [mm268370 mm268369 mm271546 mm271547 old fresh id] in X,Y,V,W.
 unfold flag. rewrite X,Y. destruct (MatchDecodeBus.powered (env(S p)));[|discriminate].
 rewrite V,W. destruct (MatchDecodeBus.powered (env p));[tauto|discriminate].
Qed.
End PipelineLoadHeldMmClock.
