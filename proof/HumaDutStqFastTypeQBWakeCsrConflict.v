From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaNative HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutBus.
Import ListNotations Frame.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutReadZero.
From Huma Require Import HumaDutLoadCore.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutReadRoute.
Import PrfEdge.

From Huma Require Import HumaDutExAluDispatch0 HumaDutCapture HumaDutExMulReady
 HumaDutStqFastTypeQBHeldDrain0 HumaDutStqFastTypeQBHeldCarry0 HumaDutStqFastTypeQBHeldPush0
 HumaDutStqFastTypeQBHeldFeedback.

From Huma Require Import HumaDutCsrNormalIssue HumaDutCsrNormalSlotMux HumaDutCsrPathResult
 HumaDutStqFastTypeQBHeldClass HumaDutStqFastTypeQBHeldDecode HumaDutStqFastTypeQBHeldStage
 HumaDutRobDoneGrant.

Module StqFastTypeQBWakeCsrConflict.
Import CsrNormalSlotMux StqFastTypeQBHeldStage.
Definition available st := flag st 52738=false /\
 (flag st 52753=false \/ flag st 56672=false).
Lemma exclusive d st : observed d st -> load st=true -> flag st 52756=false.
Proof.
 intros H Y. rewrite (CsrNormalIssue.accepted _ _ H) in Y.
 unfold CsrNormalIssue.handshake in Y. apply andb_true_iff in Y as [_ W]. apply Z.eqb_eq in W.
 destruct (flag st 52756) eqn:F;[|reflexivity].
 destruct (StqFastTypeQBHeldClass.alu _ _ H _ ExAluDispatch0.connection F) as [_ [_ Z]].
 change (StqFastTypeQBHeldDecode.which st ExAluDispatch0.port=6) in W.
 rewrite W in Z. discriminate.
Qed.
Lemma alu_free st mid d : PrfEdge.timing st mid -> observed d mid -> load st=true ->
 available st -> flag mid 52753=false.
Proof.
 intros T D Y [_ A]. pose proof T as (b&_&H&_).
 assert (U:setup ExAluDispatch0.port) by (vm_compute;repeat constructor;discriminate).
 destruct (flag mid 52753) eqn:V;[|reflexivity].
 pose proof (live _ _ _ D U V) as S.
 pose proof (proj2 (replay _ _ _ (L 52757 355 258) T U ltac:(vm_compute;repeat constructor)
    S (exclusive _ _ H Y))) as K.
 destruct (StqFastTypeQBHeldCarry0.held _ _ H K). destruct A;congruence.
Qed.
Lemma later st mid d : PrfEdge.timing st mid -> observed d mid ->
 StqFastTypeQBHeldDrain0.good st -> StqFastTypeQBHeldDrain0.good mid ->
 available st -> flag mid 56672=false.
Proof.
 intros (e&b&H&_&R&J&U) D G A [N _].
 destruct (StqFastTypeQBHeldDrain0.clear _ _ H G) as [K _].
 pose proof (proj2 (StqFastTypeQBHeldPush0.step _ _ H R K)) as X.
 pose proof ExMulReady.table0 as (_&_&_&C&_).
 pose proof (Capture.capture _ _ _ J U _ _ _ C) as F.
 change (word mid 236944=word st 324379) in F. rewrite X in F.
 destruct (flag mid 56672) eqn:V;[|reflexivity].
 rewrite (proj2 (StqFastTypeQBHeldDrain0.clear _ _ D A) V) in F.
 destruct (flag st 56683) eqn:Z;[|discriminate].
 pose proof (proj1 (StqFastTypeQBHeldFeedback.high _ _ H (ReadZero.L 56683 325 113) (ReadZero.L 52738 296 92) (ReadZero.L 56682 322 694)
     ltac:(vm_compute;reflexivity) ltac:(vm_compute;auto) ltac:(vm_compute;auto) Z)) as M.
 change (flag st 52738=true) in M. congruence.
Qed.
Lemma won d st : observed d st -> flag st 52768=true ->
 flag st 52753=false -> flag st 56672=false -> flag st 52778=false.
Proof.
 intros H C A M. pose proof (CsrPathResult.granted _ _ H C A M) as P.
 pose proof (tap_bit _ _ H 53297 296 935 ltac:(vm_compute;auto)) as X.
 assert (Y:PhysicalGuard.read d st 53296 true).
 { apply (Frame.compute _ _ H 53296 1 352 182
     (VExprBinOp VBinLOr (node 53297) (VExprPriSelectConstRange (node 53194) (RV.num 2) (RV.num 2)))
     1 ltac:(vm_compute;reflexivity)).
   unfold ev,node,RV.resize,RV.cast. cbn [evalExpr]. unfold PhysicalGuard.read in X. unfold rd in P.
   rewrite X,P. destruct (flag st 53297);reflexivity. }
 exact (ReadRoute.bit_value _ _ _ _ (RobGrant.logical_not _ _ H 52778 355 260 53296 _ ltac:(vm_compute;reflexivity) Y)).
Qed.
End StqFastTypeQBWakeCsrConflict.
