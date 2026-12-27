From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
Import ListNotations.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.

From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect.
Import Frame NativeStore Pack Select.
From Huma Require Import HumaDutBus HumaDutSlots.
Import Bus.
From Huma Require Import HumaDutLoadCore HumaDutLoadDecode.
From Huma Require Import HumaDutLoadAddress.
Import LoadLogic.
From Huma Require Import HumaDutResult HumaDutDest HumaDutCsrIrq HumaDutReadRoute.
Import Result.
From Huma Require Import HumaDutReclaim HumaDutEdgeRetire.
From Huma Require Import HumaDutRobFlags HumaDutPriority HumaDutIrqWindow HumaDutEdge
 HumaDutRobDoneBase.
Import Done.
From Huma Require Import HumaDutRobDoneWinner HumaDutRobDoneGrant HumaDutRobDoneHead
 HumaDutRobDoneCursor HumaDutRobDoneCapacity HumaDutInput HumaDutRetire HumaDutWbBase.
From Huma Require Import HumaDutRobDoneExecute HumaDutRobDoneIssueData HumaDutNpcNextPacket HumaDutRobDoneIssue
 HumaDutNpcNextHistory HumaDutNpcNextOrigin HumaDutNpcNextPort HumaDutNpcNextLife
 HumaDutNpcNextProducer HumaDutWbRobRetained HumaDutStqWrite HumaDutArbBus HumaDutCapture HumaDutMatchExtract.
From Huma Require Import HumaDutNpcDeepLaunch HumaDutNpcNextBru HumaDutNpcNextCond.
From Huma Require Import HumaDutReadZero HumaDutExAluWinner HumaDutPrfEdge HumaDutPc.
From Huma Require Import HumaDutNpcDeepGate HumaDutNpcDeepRelay HumaDutExMulMask.
From Huma Require Import HumaDutNpcDeepPacket.
From Huma Require Import HumaDutNpcDeepPartWinner HumaDutNpcDeepJointOther HumaDutNpcNextLowTable HumaDutNpcNextGates
 HumaDutNpcNextOther HumaDutWbRob HumaDutWbRobSelect HumaDutWbRobLanes HumaDutWbRobLoadRows HumaDutWbRobLoadFire
 HumaDutWbRobRest HumaDutWbRobEdge HumaDutNpcDeepJointIsolation HumaDutNpcNextPending.
From Huma Require Import HumaDutNpcDeepPartLoad HumaDutExLoadMux HumaDutExLoadPaths
 HumaDutSqNextSignals HumaDutSqNextMonitors HumaDutLdOwnerLive HumaDutLdOwnerRead HumaDutLdOwnerUnique
 HumaDutLdOwnerHistory HumaDutSqNextUpdate HumaDutSqNextAlloc HumaDutSqNextDispatch HumaDutNpcNextDispatch
 HumaDutNpcNextExpect HumaDutNpcDeepJointSilent.
From Huma Require Import HumaDutNpcDeepPartSource HumaDutStqFastTypeScShift HumaDutStqFastTypeScBank.
Module NpcDeepPartSelect.
Import ReadZero StqFastTypeScBank StqFastTypeScShift.
Record stage := Stage {enable:link; sel:link; adr:link; bus:tap}.
Definition step p q :=
 proper 1 (bus p) /\ drives (enable p) 1 (both (RV.lit 1 0) (tap_expr 1 (bus p))) /\
 drives (sel p) 1 (VExprCond (op (enable p)) (RV.lit 1 1) (op (sel q))) /\
 drives (adr p) 6 (VExprCond (op (enable p)) (RV.lit 6 0) (op (adr q))).
Definition first p :=
 proper 1 (bus p) /\ drives (enable p) 1 (both (node 95458) (tap_expr 1 (bus p))) /\
 drives (sel p) 1 (VExprCond (op (enable p)) (RV.lit 1 1) (RV.lit 1 0)) /\
 drives (adr p) 6 (VExprCond (op (enable p)) (node 95459) (RV.lit 6 0)).
Section Gates.
Variables d st:State.
Hypothesis H:observed d st.
Definition select p := atwidth (sel p) 1 /\ atwidth (adr p) 6 /\
 (flag st (id (sel p))=true -> ready st=true /\ word st (id (adr p))=target st).
Lemma zero p q : step p q -> select q -> select p.
Proof.
 intros (A&B&C&D) (E&F&G).
 assert (Y:PhysicalGuard.read d st (id (enable p)) false).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ B).
   pose proof (RobFlags.bit_at _ _ H _ A) as V.
   unfold ev,both,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st). rewrite V. reflexivity. }
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ 1 _ C ltac:(lia) Y
   ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ E)) as X.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ 0 _ D ltac:(lia) Y
   ltac:(split;[lia|reflexivity]) (PhysicalPc.get _ _ H _ _ _ _ F)) as Z.
 split;[exact (width_of _ _ _ C)|]. split;[exact (width_of _ _ _ D)|].
 unfold flag,word. rewrite (WbBase.observed_pin _ _ _ _ _ (proj2 X)),
   (WbBase.observed_pin _ _ _ _ _ (proj2 Z)). exact G.
Qed.
Lemma primary p : first p -> select p.
Proof.
 intros (A&B&C&D).
 pose proof (tap_bit _ _ H 95458 156 153 ltac:(vm_compute;auto)) as T.
 assert (Y:PhysicalGuard.read d st (id (enable p)) (ready st && (pick st 1 (bus p)=?1))).
 { apply (Frame.compute _ _ H _ _ _ _ _ _ B).
   pose proof (RobFlags.bit_at _ _ H _ A) as V.
   unfold ev,both,RV.resize,RV.cast. cbn [evalExpr]. fold (ev d st).
   unfold PhysicalGuard.read in T. change (ev d st (node 95458)=value 1 (Z.b2z (ready st))) in T.
   rewrite V,T. destruct (ready st), (pick st 1 (bus p)=?1);reflexivity. }
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ 1 0 C ltac:(lia) Y
   ltac:(split;[lia|reflexivity]) ltac:(split;[lia|reflexivity])) as X.
 pose proof (LoadLogic.mux _ _ H _ _ _ _ _ _ _ _ _ 0 D ltac:(lia) Y
   (PhysicalPc.get _ _ H 95459 6 403 360 ltac:(vm_compute;auto)) ltac:(split;[lia|reflexivity])) as Z.
 split;[exact (width_of _ _ _ C)|]. split;[exact (width_of _ _ _ D)|].
 unfold flag,word. rewrite (WbBase.observed_pin _ _ _ _ _ (proj2 X)),
   (WbBase.observed_pin _ _ _ _ _ (proj2 Z)).
 destruct (ready st), (pick st 1 (bus p)=?1);try discriminate. intros _. split;reflexivity.
Qed.
End Gates.
End NpcDeepPartSelect.
