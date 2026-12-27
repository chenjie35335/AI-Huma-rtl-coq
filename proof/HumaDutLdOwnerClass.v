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
From Huma Require Import HumaDutLoadCore HumaDutInput HumaDutEdge HumaDutCapture
  HumaDutSlotsBank0 HumaDutSlotsBank1 HumaDutSlotsBank2 HumaDutSlotsBank3
  HumaDutSlotsBank4 HumaDutCapture2 HumaStore.
Import Capture.
From Huma Require Import HumaDutStq HumaDutStqLanes HumaDutStqPack HumaDutStqArray.
Import Stq StqPack StqArray.
From Huma Require Import HumaDutStqRead HumaDutStqPorts0 HumaDutStqPorts1.
From Huma Require Import HumaDutStqTrace HumaDutStqUpdate HumaDutStqWrite LatestVisibleWrite.
From Huma Require Import HumaDutStqHistory HumaDutStoreBus HumaDutStoreDecode
 HumaDutStoreDecodeData HumaDutLoadAddress.
From Huma Require Import HumaDutStqCommit HumaDutStqGates0 HumaDutStqGates1
  HumaDutStqEffects HumaDutLoadHistory HumaDutLoadFetch HumaDutLoadDecode
  HumaDutNpc HumaDutNpcRob HumaDutEdgeRetire.
Import StqTrace StqCommit StqHistory StqWrite.
From Huma Require Import HumaDutStqProtocol HumaDutReadRoute.
Import StqProtocol LoadLogic.
From Huma Require Import HumaDutSqWbd HumaDutSqCursor.
Import SqWbd SqCursor.
From Huma Require Import HumaDutSqGates.
Import SqGates.
From Huma Require Import HumaDutSqPrefix HumaDutCsrIrq HumaDutLdEnable HumaDutRobFlags.
From Huma Require Import HumaDutSqFlush HumaDutUpstream.
From Huma Require Import HumaDutDest HumaDutReclaim.
Import StqUpdate.
From Huma Require Import HumaDutSqNextEntries.
Import SqNextEntries.
From Huma Require Import HumaDutSqNextCert HumaDutSqNextAlloc.
Import SqNextCert SqNextAlloc.
From Huma Require Import HumaDutSqNextValid HumaDutSqNextFields HumaDutRetire.
Import SqNextValid.
From Huma Require Import HumaDutSqNormal HumaDutNoWrite HumaDutLdStep HumaDutRdStep HumaDutChecker
  HumaDutRead HumaDutReadLanes HumaDutReadZero HumaDutRetire HumaDutFetchLine HumaDutLdTrace HumaDutCapture0.
From Huma Require Import HumaDutMemStep HumaDutStqDataHistory HumaDutStqDataBridge.
From Huma Require Import HumaDutStqDataMem HumaDutSqNextPermit.
From Huma Require Import HumaDutSqNextMem HumaDutStqDataIssue HumaDutStqDataExecute.
From Huma Require Import HumaDutStqDataFinal.
From Huma Require Import HumaDutSqNextUpdate HumaDutSqNextDispatch HumaDutPriority HumaDutRobDonePhysical.
Import SqNextUpdate SqNextDispatch.
From Huma Require Import HumaDutSqNextReplay HumaDutSqNextWaveCert HumaDutSqNextWaves
 HumaDutSqNextMonitors HumaDutSqNextSignals HumaDutSqNextCollision.
From Huma Require Import HumaDutSqNextGeneration.
Import SqNextGeneration SqNextSignals.
From Huma Require Import HumaDutExLoadMux HumaDutExLoadArray HumaDutExLoadMeta
 HumaDutExLoadObserver HumaDutExLoadPort HumaDutExLoadQueue HumaDutExLoadResponse
 HumaDutExLoadFinal HumaDutReadZero HumaDutPc.
Import SqNextSensors SqNextSignals.
From Huma Require Import HumaDutLdOwnerRead.
Import LdOwnerRead.
From Huma Require Import HumaDutLdOwnerPins.
Import LdOwnerPins.
From Huma Require Import HumaDutLdOwnerPaths HumaDutLdOwnerHistory HumaDutLdOwnerUpdate HumaDutStqDataReg.
Import LdOwnerPaths LdOwnerHistory LdOwnerUpdate.
From Huma Require Import HumaDutMatchPath.
From Huma Require Import HumaDutLdOwnerMux.
Import LdOwnerMux.
From Huma Require Import HumaDutLdOwnerEnable HumaDutLdOwnerWinner.
From Huma Require Import HumaDutLdOwnerMatrix.
Import LdOwnerMatrix.
Module LdOwnerClass.
Definition eligible st d :=
 word st (id (kind d)) = 5 \/ word st (id (kind d)) = 18.
Definition choice st i d :=
 flag_of st (ready d) && (grab st (mask d) i 1 =? 1).
Section Frame.
Variables d st:State.
Hypothesis H : observed d st.
Local Notation B := (PhysicalGuard.read d st).
Local Notation E := (ev d st).
Lemma both p e f x y : drives p 1 (la e f) ->
 E e = value 1 (Z.b2z x) -> E f = value 1 (Z.b2z y) -> B (id p) (x && y).
Proof.
 intros D A C. apply (compute _ _ H _ _ _ _ _ _ D).
 unfold la,ev,RV.resize,RV.cast. cbn [evalExpr sfbits]. unfold ev in A,C.
 rewrite A,C. destruct x,y;reflexivity.
Qed.
Lemma eq5 p k a :
 at_pin k 5 -> 0<=a<32 -> drives p 1 (VExprBinOp VBinEq (ref k) (RV.lit 5 a)) ->
 B (id p) (word st (id k) =? a).
Proof.
 intros T A D. destruct (PhysicalPc.get d st H _ _ _ _ T) as [X V].
 set (x:=word st (id k)) in *. change (0<=a<2^5) in A.
 apply (compute _ _ H _ _ _ _ _ _ D).
 unfold ev,ref,node,RV.resize,RV.cast. cbn [evalExpr]. unfold rd in V. rewrite V.
 change (ev d st (RV.resize 1 (RV.lit 1 (Z.b2z (x mod 2^5 =? a mod 2^5)))) =
   value 1 (Z.b2z (x =? a))).
 rewrite (Z.mod_small _ _ X),(Z.mod_small _ _ A). destruct (x =? a);reflexivity.
Qed.
Lemma decision x i p r : at_pin (ready p) 1 -> at_pin (mask p) 8 ->
 0<=i<8 -> stage x i (p,r) -> B (id (go x)) (choice st i p).
Proof.
 intros X Y I [_ [T _]].
 exact (both _ _ _ _ _ T (StqWrite.flagbit _ _ H _ X)
  (RobFlags.bit_at d st H (read_field (mask p) 8 i) ltac:(split;[exact Y|cbn [read_field offset Bus.size];lia]))).
Qed.
Lemma classify p i o : 0<=i<8 -> 0<=o<8 -> layout p o ->
 choice st i p = true -> eligible st p.
Proof.
 intros I O (R & W & M & K & D & N & T & L & A & C & J & X & Y & Z & Q) G.
 pose proof (eq5 _ _ 5 T ltac:(lia) L) as F.
 pose proof (eq5 _ _ 18 T ltac:(lia) A) as U.
 destruct (word st (id (kind p)) =? 5) eqn:E5;[left;now apply Z.eqb_eq|].
 destruct (word st (id (kind p)) =? 18) eqn:E18;[right;now apply Z.eqb_eq|].
 pose proof (both _ _ _ _ _ C U (StqWrite.flagbit _ _ H _ N)) as V.
 assert (B0:B (id (allowed p)) false).
 { apply (compute _ _ H _ _ _ _ _ _ J).
   unfold ev,ref,node,RV.resize,RV.cast. cbn [evalExpr sfbits].
   unfold PhysicalGuard.read in F,V. rewrite F,V. reflexivity. }
 pose proof (both _ _ _ _ _ X (RobFlags.bit_at d st H (read_field (offered p) 8 o)
   ltac:(split;[exact D|cbn [read_field offset Bus.size];lia])) B0) as E0.
 rewrite andb_false_r in E0.
 pose proof (both _ _ _ _ _ Y E0 (StqWrite.flagbit _ _ H _ K)) as E1.
 pose proof (both _ _ _ _ _ Z E1 (StqWrite.flagbit _ _ H _ M)) as E2.
 pose proof (mux d st H _ _ _ _ _ _ _ _ _ 0 Q ltac:(lia) E2
   (StqWrite.full d st H _ 8 ltac:(lia) W) (conj (A:=0<=0<2^8) ltac:(lia) eq_refl)) as U0.
 pose proof (Stq.result _ _ H _ _ _ _ Q (proj2 U0)) as Z0.
 unfold choice,grab,cut in G. apply andb_true_iff in G as [_ G]. rewrite Z0 in G.
 change ((bitSlice 0 i (i+1) =? 1) = true) in G.
 rewrite Reclaim.extract,Z.bits_0 in G by lia. discriminate.
Qed.
End Frame.
End LdOwnerClass.
