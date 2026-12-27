From Coq Require Import List ZArith Bool Lia PrimString.
From Pfv Require Import Lib.Lib Lang.Syntax Lang.Analysis Lang.Semantics.
From HumaDut Require Import HumaCircuit HumaRTLIL.
From Huma Require Import HumaDutTrace HumaNative HumaNativeSweep HumaDutUnique HumaDutDecl HumaDutGuard.
From coqutil.Z Require Import BitOps.
From Huma Require Import HumaDutFrame HumaDutStore HumaDutPack HumaDutSelect HumaDutBus
  HumaDutInput HumaDutSlots HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2
  HumaDutSlotsBank3 HumaDutSlotsBank4 HumaDutRetire HumaDutWbBase.
Import ListNotations Frame NativeStore.
#[local] Existing Instance RV.ids.
#[local] Existing Instance RV.ops.
#[local] Existing Instance SZ_sz_ops.
#[local] Existing Instance hmap_array_ops.
Local Open Scope Z_scope.
Local Opaque inputs cells outputs unpack_pages declsVModuleDecl.
From Huma Require Import HumaDutEdge HumaDutReadZero HumaDutPrfBank HumaDutPrfPort HumaDutDest.
From Huma Require Import HumaDutPrf HumaDutReadBank HumaDutEdgeRetire HumaDutLoadCore HumaDutPc.
Import Bus ReadZero LoadLogic.
From Huma Require Import HumaDutPrfEdge HumaDutPrfUpdate HumaDutPrfHistory HumaDutPrfWriter HumaDutReadRoute.
Import PrfEdge.
From Huma Require Import HumaDutArb.
Import Arb.
From Huma Require Import HumaDutArbSources HumaDutArbLatch HumaDutArbKill HumaDutArbVectors HumaDutArbBus.
Import ArbSources.
From Huma Require Import HumaDutArbIssue HumaDutArbProducer HumaDutArbExec HumaDutArbInteger.
From Huma Require Import HumaDutArbResults.
From Huma Require Import HumaDutWbRobRest HumaDutWbRobEdge HumaDutWbRobRetained HumaDutWbRobAlloc
 HumaDutMatchTree HumaDutMatchDispatch HumaDutMatchMux HumaDutMatchRoutes HumaDutMatchLatch
 HumaDutMatchPath HumaDutStqWrite HumaDutCapture.
From Huma Require Import HumaDutGprOriginCert HumaDutGprOriginEdge HumaDutWbRobOrigin.
From Huma Require Import HumaDutGprCommit HumaDutWb HumaDutRobMask HumaDutRobFlags
 HumaDutCsrIrq HumaDutRobDoneIndex HumaDutRobDoneBase HumaDutRobDoneCursor HumaDutRobDonePort
 HumaDutRobDonePhysical HumaDutSqNextFields HumaDutSqNextEntries HumaDutGprOriginDispatch
 HumaDutWbRobCapture HumaDutMatchHistory HumaDutMatchReplay HumaDutMatchWrite.
From Huma Require Import HumaDutGprOrigin HumaDutMatchRead HumaDutMatchMux HumaDutMatchPort
  HumaDutFetchLine HumaDutCapture0 HumaDutPriority HumaDutChecker HumaDutLoadDecode.
From Huma Require Import HumaDutGprOriginMatch HumaDutGprOriginId HumaDutGprOriginLink
 HumaDutRobDoneHistory HumaDutResultRd HumaDutWbRobCommit HumaDutGprAddr HumaDutUValue HumaDutExLoadReplay.
From Huma Require Import HumaDutGprOriginCommit HumaDutWbRobTagTrace HumaDutWbRobAlloc HumaDutWbRobRetained HumaDutPrf.
Module OriginTag.
Import GprOrigin WbRobRetained.
Definition tag z:=StqWrite.cut z 161 7.
Lemma recorded start env s j n :
 DutTrace.legal start env s (S j) -> (n<128)%nat ->
 recorded_tag (fst (s (S j))) n = tag (replay s (S j) n).
Proof.
 induction j as [|j IH];intros L N;pose proof (DutEdge.previous _ _ _ _ L) as P.
 - destruct (WbRobEdge.replaced (fst (s O)) n) eqn:A.
   + rewrite (WbRobAlloc.capture _ _ _ _ _ L N A),(first _ _ _ P). reflexivity.
   + rewrite (WbRobTag.capture _ _ _ _ _ L N A),(first _ _ _ P). reflexivity.
 - cbn [replay]. destruct (WbRobEdge.replaced (fst (s (S j))) n) eqn:A.
   + rewrite (WbRobAlloc.capture _ _ _ _ _ L N A),(WbRobOrigin.incoming_tag _ _ _ _ _ P N).
     destruct (flag (fst (s (S j))) PhysicalGuard.running);[|reflexivity].
     unfold packet_at. destruct (WbRobOrigin.choice _ _);reflexivity.
   + rewrite (WbRobTag.capture _ _ _ _ _ L N A).
     destruct (flag (fst (s (S j))) PhysicalGuard.running);[exact (IH P N)|reflexivity].
Qed.
Theorem physical start env s j i :
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 Prf.preg (fst (s (S j))) i = tag (source s (S j) i).
Proof.
 intros L I. destruct (Frame.at_edge _ _ _ _ L) as [d H].
 pose proof (RobCursor.on_trace _ _ _ _ L) as V.
 rewrite (slot_tag _ _ _ H V I). exact (recorded _ _ _ _ _ L (proj1 (RobPort.coordinates _ _ V I))).
Qed.
Lemma consistent start env s j i :
 DutTrace.legal start env s (S j) -> (i<8)%nat ->
 Priority.event (env j) (env (S j)) (fst (s j)) i ->
 Prf.preg (fst (s j)) i<>0 -> GprOriginCommit.consistent env s j i.
Proof.
 intros L I E NZ. pose proof (DutEdge.previous _ _ _ _ L) as P.
 destruct j as [|j].
 - destruct E as [_ [R _]]. destruct P as (m & ins & outs & rows & _ & _ & _ & _ & _ & Z & _).
   discriminate (Retire.unique _ _ _ _ _ R Z).
 - left. intro X. rewrite (physical _ _ _ _ _ P I),X in NZ. apply NZ. reflexivity.
Qed.
End OriginTag.
