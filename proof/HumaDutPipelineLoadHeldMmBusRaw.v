From Huma Require Import HumaDutResultCheck.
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
From Huma Require Import HumaDutEdge HumaNative HumaDutSelect. 
Import LoadLogic ExLoadMux NpcDeepLdEval NpcBankCheck Select.
From Huma Require Import HumaDutPipelineLoadHeldMmGates HumaDutPipelineLoadHeldMmLatch
 HumaDutPipelineLoadHeldMmBusy HumaDutPipelineLoadHeldMmDone HumaDutPipelineLoadHeldMmClock HumaDutStore.
From Huma Require Import HumaDutPipelineLoadHeldMmHistory HumaDutCapture.
Import NativeStore NpcDeepLdIqS2Record.
Module PipelineLoadHeldMmBusRaw.
Definition valid:=R (L 268383 871 1120) (L 199079 511 139) (L 295614 513 212) (L 295617 517 320) (L 295620 519 142) (L 371242 3 2070).
Definition take:=L 194941 102 628.
Definition pop:=L 194942 106 516.
Definition bus r w e:=
 atwidth (old r) w /\
 row_at inputs (ReadZero.page (dummy r)) (ReadZero.idx (dummy r))=Some (RV.Eqn (id (dummy r)) w false None (RV.resize w (RV.lit 1 0))) /\
 drives (fresh r) w (VExprCond (op pop) (RV.lit w 0) (op (old r))) /\
 drives (a r) w (VExprCond (op take) (op (dummy r)) (op (fresh r))) /\
 drives (b r) w (VExprCond (op take) e (op (a r))) /\
 drives (c r) w (VExprCond (node 2) (op (b r)) (RV.lit w 0)) /\
 Capture.ff w (direct (old r) w) (direct (c r) w).
Definition reg0:=R (L 268488 871 1225) (L 324395 111 505) (L 324396 117 443) (L 324401 120 197) (L 324391 123 472) (L 379801 7 1455).
Definition reg1:=R (L 268489 871 1226) (L 324397 111 506) (L 324398 117 444) (L 324402 120 198) (L 324392 123 473) (L 379802 7 1456).
Definition reg2:=R (L 268490 871 1227) (L 324399 111 507) (L 324400 117 445) (L 324403 120 199) (L 324394 123 474) (L 379803 7 1457).
Definition accepted:=R (L 268382 871 1119) (L 199071 504 447) (L 295618 504 845) (L 295619 507 112) (L 295622 509 100) (L 371243 3 2071).
Lemma checkedAcc:ok accepted 1.
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma checked:ok valid 1 /\ atwidth take 1 /\ atwidth pop 1 /\
 bus reg0 512 (node 268599) /\ bus reg1 4 (node 268608) /\ bus reg2 1 (RV.lit 1 1).
Proof. vm_compute;repeat constructor;discriminate. Qed.
Lemma step init env s p r w e y:
 DutTrace.legal init env s (S p) -> 0<w -> bus r w e ->
 (forall g, observed g (fst(s p)) -> good g (fst(s p)) w e y) ->
 word (fst(s(S p))) (id (old r))=if MatchDecodeBus.powered (env p) then
 (if flag (fst(s p)) 194941 then y else if flag (fst(s p)) 194942 then 0 else word (fst(s p)) (id (old r))) else 0.
Proof.
 intros T. pose proof (DutEdge.previous _ _ _ _ T) as L0. destruct (DutInput.at_edge _ _ _ _ L0) as [g [H [I J]]]. set (st:=fst(s p)) in *.
 assert (A:forall k w0 pn n,row_at inputs pn n=Some (RV.Eqn k w0 false None (RV.resize w0 (RV.lit 1 0))) ->
    good g st w0 (node k) (word (env p) k)).
 { intros k w0 pn n X. destruct (J _ _ _ X) as [z [B Z]].
   change (sfind k (env p)=value w0 z) in Z. unfold word. rewrite Z. split;[exact B|exact (eq_trans (I _ _ _ X) Z)]. }
 intros W (O&X&F&A0&B0&C0&U) E.
 destruct (DutEdge.at_edge _ _ _ _ T) as [d [D G]].
 pose proof (Capture.capture _ _ _ D G _ _ _ U) as Cap.
 change (word (fst(s(S p))) (id (old r))=word st (id (c r))) in Cap.
 assert (Run:PhysicalGuard.read g st 2 (MatchDecodeBus.powered (env p))).
 { destruct (J _ _ _ Retire.reset_row) as [z [B Z]].
   change (0<=z<2) in B. change (sfind 2 (env p)=value 1 z) in Z.
   unfold MatchDecodeBus.powered,flag,word. rewrite Z. pose proof (eq_trans (I _ _ _ Retire.reset_row) Z) as V.
   assert (z=0 \/ z=1) as [-> | ->] by lia;exact V. }
 destruct checked as [_ [Ti [Po _]]].
 assert (Zero:good g st w (RV.lit w 0) 0).
 { split;[pose proof (Z.pow_pos_nonneg 2 w ltac:(lia) ltac:(lia));lia|reflexivity]. }
 pose proof (ExLoadResponse.conditional _ _ H _ _ _ _ _ _ _ _ W F (tap_bit _ _ H _ _ _ Po)
   Zero (PhysicalPc.get _ _ H _ _ _ _ O)) as V.
 pose proof (ExLoadResponse.conditional _ _ H _ _ _ _ _ _ _ _ W A0 (tap_bit _ _ H _ _ _ Ti)
   (A _ _ _ _ X) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ F))) as A1.
 pose proof (ExLoadResponse.conditional _ _ H _ _ _ _ _ _ _ _ W B0 (tap_bit _ _ H _ _ _ Ti)
   (E _ H) (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ A0))) as B1.
 pose proof (ExLoadResponse.conditional _ _ H _ _ _ _ _ _ _ _ W C0 Run
   (PhysicalPc.get _ _ H _ _ _ _ (width_of _ _ _ B0)) Zero) as C1.
 change (word st (id (fresh r))=if flag st 194942 then 0 else word st (id (old r))) in V. rewrite Cap,C1,B1,A1,V. fold st. change (id take) with 194941. destruct (flag st 194941);reflexivity.
Qed.
End PipelineLoadHeldMmBusRaw.
